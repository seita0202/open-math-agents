import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1

-- Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1
-- Credit: @seita0202
-- H3 := ∀ (a b : ℕ) (C : Finset ℕ), 152 ≤ a → a ≤ 153 → 143 ≤ b → b < a →     C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →     87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →     ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-!
The rank envelope and free-mask search follow the accepted H1 and H2 proofs of this
reduction. The two-translate rank bound follows the accepted maximum-156 proof.
Here the bound uses the actual largest and second-largest elements.
-/

namespace OMA.SumDistinct9.H3

open Finset

/-- Wrap each kernel decision in a definition to check chunks sequentially. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)

end

/-- Packed rows of lower bounds for the rank increments. -/
def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => (1, 4, 137, 0x404040404040404040404040404380400000000000000000000000000000000010101010101010101010101010101011002)
  | 1, 2 => (1, 8, 137, 0x4040404040404040404040404340400000000000000000000000000000000000001010101010101010101010101010e0300000000000000000000000000000100818000404040404040404040404040404381000000000000000000000000000000000010101010101010101010101010101011003)
  | 1, 3 => (1, 16, 137, 0x40404040404041c04000000000000000000000000000000000000000000000000000101010101010107030000000000000000000000000000000000000000000000000040404040404040c2010000000000000000000000000000004020a0000000000010101010101010101010a0600000000000000000000000000000000000000404040404040404040404040404381c000000000000000000000000000004020f010101010101010101010101010103100600000000000000000000000000000100838000404040404040404040404040404381c00000000000000000000000000000000010101010101010101010101010101011004)
  | 1, 4 => (1, 32, 137, 0x4040400000000000000000000000000000000000000000000000000000000000101010303000000000000000000000000000000000000000000000000000000004040404041414000000000000000000000000000008020a0000000000000001010101010101030806000000000000000000000000000001008380000000000000000040404040404041c20000000000000000000000000000000000000000000000000000001010101010106090000000000000000000000000000000000000000000000000000404040404040c1c280000000000000000000000000000040216000000000000000000010101010101060b00000000000000000000000000020301050000000000000000404040404040c14202c0000000000000000000000000004080418000000000000010101010101010103090c00000000000000000000000000000100868000000000000000404040404040404203400000000000000000000000000000000000000000101010101010101010101010c0d0000000000000000000000000000010086c04040404040404040404040404040c40300000000000000000000000040404080815010101010101010101010101010103100b00000000000000000000000000000100858000004040404040404040404040404342800000000000000000000000000000000010101010101010101010101010101011005)
  | 1, 5 => (1, 58, 169, 0x105020600000000000000000000000000000000000002008380000000000000000000000000000000000040c082000000000000000000000000000000000000004021200000000000000000000000000000000000001010a000000000000000000000000000000000000000000000000000000000000000000000000000000004042c00000000000000000000000000000000000000000000000000000000000000000000000000000001010d000000000000000000000000000000000000010086800000000000000000000000000000000000004043800000000000000000000000000000000000000000000000000000000000000000000000000000001010f000000000000000000000000000000000000000000000000000000000000000000000000000000414084000000000000000000000000000000000080c14061e0000000000000000000000000000000103050904100000000000000000000000000000000001020401888000000000000000000000000000000000404140c480000000000000000000000000000000000080c042400000000000000000000000000010101010305061300000000000000000000000000000000000102010a00000000000000000000004040404040404040c245000000000000000000000000000000000000004022a000000000000000000000000010101010101010715000000000000000000000000000000000000000000000000000000000000000000000000404040404145400000000000000000000000000000000000000000000000000000000000000000000000001010103041600000000000000000000000000000000000001008b800000000000000000000000000000404040404145c0000000000000000000000000000000000080c042c00000000000000000000000000000000010305031700000000000000000000000000000000000001808b80000000000000000000000000404040404040c1c58000000000000000000000000000204040810140c2800000000000000000000000101010101030709081500000000000000000000000000000000000203010b0000000000000000000000000040404040c141c1c580000000000000000000000000000000004080c062e00000000000000000000000001010101010305071700000000000000000000000000000001010102020b00000000000000000000004040404040404040c245c00000000000000000000000000000000000004022e0000000000000000000000010101010101010108160000000000000000000000000000000000000000000000000000000000004040404040404040404042c54000000000000000000000000000000000000000000000000000001010101010000000000010101030e1400000000000000000000000000000001010102020940400000000000000000000000404040c0c0c14503c0000000000000000000000000000000202040808200000000000000000000000000001010101010306100000000000000000000000000000000000000100878000000000000000000000000040404040404041c3400000000000000000000000000000000000000000000000000000000000000010101010101010101090b)
  | 1, 6 => (13, 99, 81, 0x14022c000000000000090d02170000000000000305010c000000000000414240c640000000000080c1406320000000001030509041a0000000000010204018d800000000000004140870000000000000080c04380000000000000305021d0000000000000001808f0000000000000040c08780000000000000004023e000000000000000000000000000000000000000000000000000000004047c0000000000000000000000000000000000010121000000000000000100908000000000000000404880000000000000000000000000000000000000000000000000000000000000000000000000000404900000000000000006024600000000000000030124000000000000000000000000000000000000404940000000000000000000000000000000000000000000000000000008201128000000000000000c04980000000000000004024c000000000001090d03250000000305068809029180000041424343c4c1890000000080c14181c0a4a0000010305090b0d062600000102040506060313000000004141c2c2c149c00000000080c10140850000000030505060b05280000000000018284019480000000000040c1c0ca400000004040810140a500000000001030709042900000000000002030115000000004040c141c14a8000000000004080c06560000010101010305062b000000000101010202154040404040004040c24ac000000000000000402560000000000000001012a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002025400000000000000000000000000000000000000000000000000000000000000000000000000204045000000000000000010129000000000000000080948000000000000000404a00000000000020406064c0000000202040608052300000000000102838192000000000000008100894000000000002040e064a000000000000010702260000000000000203011300000000000141c240c940000000000020c10064c00000000010305070426000000010101020302928000004040c0c0c14188c000000000000040804480000000000010103032400000000000000010091800040404040404041c840000000000000000000000000001010101010523)
  | 1, 7 => (61, 154, 58, 0x1501400000000304009040000000d0f02410000000283809080000090d0f034201828344048150405090d0f13054201018283038150d0305090b0d06448102028303019100105070b0b05450001018202811180003050505044700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001005340000000107024e0000000101809380000050709034d000000418200d380001030507044e0080408101815350103030305064b0000000081009300000010103034c)
  | 2, 1 => (1, 8, 209, 0x40404040404180400000000000000000000000000000204040404040404040414040000000000000000000001010102020202020202020202020e0300000000000000000000000000000000000000000000000180818000000000000000404040404040404040404040404040404441000000000020202020202020202020404040404040404040428090101010101010101010101010202020202020202020202021903)
  | 2, 2 => (1, 16, 209, 0x404040c0400000000000000000000000000000000000000000002040406040000000000000000000000000000000000000000000002020203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040404101010000000000000000000000000000000000000000002040404080a0000000000000000000000000000000000000000000202030306000000000000000000000000000000000000000000000182010300000000000000000000000000000000000040404040404101c1c000000000000000000000000000204040404040404040408160e000000000000000001010102020202020202020202020205100600000000000000000000000000000000000000000000000180838000000000000000404040404040404040404040404040404441c000000000202020202020202020204040404040404040404280d0101010101010101010101010202020202020202020202021904)
  | 2, 3 => (1, 32, 209, 0x404040000000000000000000000000000000000000000000000040204000000000000000000000000000000000000000000000002010300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004041400000000000000000000000000000000000000000000020a040a0000000000000000000000000000000000000000000002030206000000000000000000000000000000000000000000000002008380000000000000000000000000000000000000000000404100c2000000000000000000000000000000000000000020404040c0a10000000000000000000000000000000000000000002020306040900000000000000000000000000000000000000000000018201050000000000000000000000000000000000000000000040c180c280000000000000000000000000000000000000000000204080616000000000000000000000000000000000000000000010202030b0000000000000000000000000000000000000000000003048105000000000000000000000000000000000000000000004101c0c2c00000000000000000000000000000000000000000004040a0618000000000000000000000000000000000000000102030303050c000000000000000000000000000000000000000000018182018680000000000000000000000000000000000000404040410141834000000000000000000000000000000000002020404040a0c0e18000000000000000000000000000000000000000202020306050d00000000000000000000000000000000000000000001818301868000000000000000000000000000000040404040404101018243000000000000000000000020404040404040404040808080e1c14000000000000000001010102020202020202020202020205100b00000000000000000000000000000000000000000000000180858000000000000000404040404040404040404040404040404442800000000020202020202020202020404040404040404040428110101010101010101010101010202020202020202020202021905)
  | 2, 4 => (1, 58, 209, 0x2010600000000000000000000000000000000000000000000000180838000000000000000000000000000000000000000000000414082000000000000000000000000000000000000000000000020a0412000000000000000000000000000000000000000000000203020a00000000000000000000000000000000000000000000020401050000000000000000000000000000000000000000000001020082c00000000000000000000000000000000000000000000020a0418000000000000000000000000000000000000000000000003010d000000000000000000000000000000000000000000000103810680000000000000000000000000000000000000000000000140438000000000000000000000000000000000000000000000002021e000000000000000000000000000000000000000000000102020f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041408400000000000000000000000000000000000000000020a101a081e00000000000000000000000000000000000000000203060b041000000000000000000000000000000000000000000000820401888000000000000000000000000000000000000000000040c1c0c48000000000000000000000000000000000000000000060a0c06240000000000000000000000000000000000000000000203070313000000000000000000000000000000000000000000008183018a00000000000000000000000000000000000000000000410240c5000000000000000000000000000000000000000000000040c042a0000000000000000000000000000000000000000000204080315000000000000000000000000000000000000000002038406020a000000000000000000000000000000000000000041014203014540000000000000000000000000000000000000004040a0a120a2c00000000000000000000000000000000000102030303070c0716000000000000000000000000000000000000000181820385028b8000000000000000000000000000000000000040410101c20185c00000000000000000000000000000000000204040a0c10180e2c0000000000000000000000000000000000010102030405070717000000000000000000000000000000000000000101018304028b800000000000000000000000000000000000000081014181814580000000000000000000000000000000000040208080e18200e2800000000000000000000000000000000000000020204080b0515000000000000000000000000000000000000000000000304810b0000000000000000000000000000000000000000004101c241058000000000000000000000000000000000000000002040a0c082e0000000000000000000000000000000000000000000303060317000000000000000000000000000000000000000101020202028b0000000000000000000000000000000000000000404100c14145c000000000000000000000000000000000000020404040a0c0c2e0000000000000000000000000000000000000103030306070616000000000000000000000000000000000101818202020384040a0000000000000000000000000000000040000040c0c1014202454000000000000000000000000000000000002020404080a100e2a000000000000000000000000000000000002020202050508071400000000000000000000000000000000000001818183030403090000000000000000000000004040404040410101018181824343c00000000000000000000020404040404040404040808080e1c20000000000000000001010102020202020202020202020204101000000000000000000000000000000000000000000000000180878000000000000000404040400000004040404040404040404443400000000020200000000020202020404040404040404040428150000000000000000000101010102020202020202020202021906)
  | 2, 5 => (5, 88, 98, 0x90d021e000000000000000141c2c0c7c00000000000203060a0b051f000000000040c1c2c4050187800000000000307081014051f000000000000008183444108000000000000000070b0f032100000000000041828384c148400000000000004080c1104220000000000000000c1c280c8c0000000000000004080b03230000000000000000010200890000000000000000004080224000000000000004143848108c0000000000000003070b03240000000000000000814280c940000000000000004060b032500000000000000000101808980000000000000000000701260000000000000000c1c200c9400000000000000000305022600000000000000000001404980000000000000001080d0325000000000001428446064148c000000000003090d121405240000000000010202c3444149400000000000005060b0e0426000000000000004182c4410980000000000000003080d032700000000000000000142808a00000000000000002080e03280000000000000000818280ca40000000000000004060a03290000000000000101c242810a00000000000000306070b042900000000000000c141c2810a80000000000020204060d052a000000000000000000c2408ac00000000000000000309022b0000000000000001828380ca800000000000000020708032b00000000000000000082808ac00000000000002070b0f042a0000000001c20303c405018a00000000002080c0d1014062900000000000142430344414a8000000000206090a0e14062a00000000000100c20304414ac000000000001060a0a0e052b0000000041420202c3c501ca800000003030606060a0f072b00000000004101020344018ac0000000305070a0a0d0e072a0041414182020202c3c5028a00203010303040607090c0a29800000008080c10181c282ca400000000020304060b0e06280000000080c18202430301c980204050707090d1014190a23004080c101020202c384428900000000003030606080b062500000000000000c18202c109400000000000000010508032600000000000000000102008980000000000000304050704250000000000000000004100898000000000000000002040226000000000000000080c180c940000000000010204050505230000000000000040c10181090000000000000000103060324000000000000008081420108c000000000203050508090621004080c1414141818242828780101020202050505070a0a1f00000000808080c181c281c7c0000000002040406070a061e0000000081010101c1c281c72020202020505050808090b190000000000c0c0c0c1818186800000001010101010104071c0000000000408080408081878000000000001010000020520)
  | 2, 6 => (42, 131, 89, 0x161a024900000000000009098b01a500034440000000090a02118001600000000004048108e0000000000000000210148000000000000000d91012480000000000587080981124000000002028323c4a0a94000000000d11121a1e054b000000000007890d8f8225800000000000000606c0930000000000000242a34069800000000000019221f034b000000000000098b8d81a680000000000003848540d3c00000000000000101804a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c029000000000000000161a024900000000000008098a01a5000000000000000304009300000000000000000000000000000000000000000000000000000000005088a81a400000082438485464781d180000040c1a1a20262c0e8e000008040b0b000f140747800102800000080a8c05230000000000000243c480d1c00000000000000121a0492000000000000000507024b)
  | 3, 1 => (1, 16, 145, 0x404040c0400000000000000000000000000000404040400000000000000000000000000000203020300000000000000000000000000008181818200000000000000000000000041010101014100000000000000000040808080808080a100a000000000001020202030303030303050b06000000000000000000000000000002030103000000004040404040404040404040414341e0202020202020404040404040404040c220e000000000000010202030303030306060a06000000000000808081818181818181818583800000404040408080c10101010101010381c000002040408080808080808080808081c0d010101020203030303030303030303031104)
  | 3, 2 => (1, 32, 169, 0x4040400000000000000000000000000000000000004020400000000000000000000000000000000000002010300000000000000000000000000000000000101810200000000000000000000000000000000000081008140000000000000000000000000000000606080a080a000000000000000000000000000000000103060306000000000000000000000000000000000000030083800000000000000000000000000000000000414082000000000000000000000000000000004040410081000000000000000000000000000000000010307030900000000000000000000000000000000008182018500000000000000000000000000000000000082408280000000000000000000000000000000000040a041600000000000000000000000000000001020309040b00000000000000000000000000000102830505028500000000000000000000000000000080c1c1c1c142c000000000000000000000000000000040a0e10081800000000000000000000000000000205060809050c000000000000000000000000000001818183848286800000000000000000000000004101010101c241c34000000000000000004080808080808080810141618000000000000010202020303030303030305090d0d0000000000000000000000000000000002020401868000000000404040404040404040404041414243c320202020202020402040404040404040c0c12122814000000000000000000010202030303030306060a0b000000000000000000808081818181818181818585800000000000404040408080c101010101010103828000000000002040408080808080808080808081c10000001010101020203030303030303030303031105)
  | 3, 3 => (1, 59, 169, 0x6020c00000000000000000000000000000000000306020600000000000000000000000000000000000003808380000000000000000000000000000000000041c08200000000000000000000000000000000000040c041200000000000000000000000000000000000103020a000000000000000000000000000000000002050105000000000000000000000000000000000000420082c0000000000000000000000000000000000000a021800000000000000000000000000000000000002010d000000000000000000000000000000000000038086800000000000000000000000000000000000014043800000000000000000000000000000000000008021e00000000000000000000000000000000000207020f000000000000000000000000000000000000028088000000000000000000000000000000000000c200840000000000000000000000000000000020c141e081e0000000000000000000000000000000105090c04100000000000000000000000000000000002030601888000000000000000000000000000000000c1c340c480000000000000000000000000000000c10181e08240000000000000000000000000000030608090f051300000000000000000000000000010181838486830a0000000000000000000000000000810101c243c1850000000000000000000000000000606060808140c2a0000000000000000000000000000010303090d051500000000000000000000000000000003050609020a0000000000000000000000000000004141c2c441454000000000000000000000000000002040c0c180a2c0000000000000000000000000001030203090f061600000000000000000000000000008080820285830b8000000000000000000000000000000040c2024105c000000000000000000000000000002040a14240a2c0000000000000000000000000000000002050b031700000000000000000000000000000000018285818b8000000000000000000000000000408101c2c481858000000000000000000000002060c0e1c1e24261028000000000000000000000000010406070a0f10071500000000000000000000000000010283040686830b0000000000000000000000000040814182828281c580000000000000000000000000000040a0c14160a2e00000000000000000000000000000305090b0b051700000000000000000000000000008304850606830b000000000000000000000000000000c1c1c2834145c00000000000000000000000000040c0e0e161a0c2e00000000000000000000000205060608080b0d081600000000000000000001818183838404040607050a000000000000000000004101010101c1c1c24342854000000000000000408080808080808080c1018182a0000000001020202030303030303030307070b0f14000000000000000000000000000202020304050309004040400000004040404040408141420242c304c3e0202000000000000040402020204040c0c12122820000000000000000000010102020303030306060a10000000000000000000808081818181818181818587800000000000404040408080c101010101010103834000000000002040408060608080808080808081c14000000010101010202020303030303030303031007)
  | 3, 4 => (9, 98, 99, 0xe011700000000000000000162404300000000000000001c34480c640000000000020406078b028c800000000000007090f16041a000000000000004121a28083600000000000000418244010700000000000000102058b020e000000000000000030a11031d000000000000000000e20043c0000000000000001c344c0c7800000000000000030608018f800000000000003090d0f041f000000000040e141c2c380c3c00000000000041024485c147c00000000000001030789821000000000000000004080f03210000000000000000a14220642000000000000000081c3c0c8800000000000000000106011180000000000000000020d022300000000000000000000c024800000000000000000042c08900000000000000000868b819180000000000000000010e0224000000000000000000008024a000000000000000000030049400000000000000000002009300000000000000000000c0126000000000000000041e30064a00000000000000000184808980000000000000000030901130000000000000000a12160325000000000081c26303a440c4600000000000204450607c149000000000000104888a0d82928000000000000060c111604260000000000004121c262c0a4c0000000000000182c4054109c0000000000000084068982140000000000000020a0f1604280000000000000020c1c2a08520000000000000102c486410a4000000000005088a8c8e029400000000000060c13161c0529000000000000414202c340a54000000000001c384c587014a80000000000030688088b8295800000000050b0e101418062b000000814161a22282c381054000041c1c2830303c445c24ac00030303858405860609049580406040608080a0e15190a2a000040a0e141c28303440125000000000818344c54647c1ca400000000018407090a0d031500000000102090d0f151d072a00000000000020c18222e0a5600000000000001434344c10ac0000000000010507098d029500000000000000505050c042b000000000000000060a160656000000000000000101c300ca80000000000818385078a831400000000000010306090d05290000000000002060e121c0a52000000000040c1c1c283418a000000081830485068789041300005090b0b0f1114181c092300000000812161e2228340e480000000001424303c445418940000000001840587888b03128000000000002060b0f130526000000000000206101c200a4c000000000040418343434189400000000000000020304819300000000000000001060703260000000000000000a0c18064a0000000000010182c4044148c000000000000828486888292000000000000306090d100524000000000081012161c220c46000081420242830303c44248583838385858606060809058f002050608080b0b010b110a1f206060e0e0e00000c1820163f01010000000041c242c3c2c790202000000000001830305900010200000000000003030a22)
  | 3, 5 => (52, 149, 77, 0x3201410000000000015990121000000000094a4c00d0c00000003a444a58088800015191d2027320644000000b8c0f931682a2800000006070889411180000000202a343a0890000000000001315024a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262c02480000000000d909381a480000000507090a01124000002e3a464e520a9121c211e2400363c0846000000b8000179a82a380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042029c00000001b1f2327044d0098b0d8f11129383a600203c4c586474801d380000c1a16262c300ca000000060009120d0552000000000000000000000000000000000c80518000000000005662048e00000000000262c024800000000d8f9397822400000000007088a00d2400000002e3a3e4a0892000000000181e220349)
  | 4, 1 => (1, 32, 202, 0x1010100000000000000000000000000000000000000000000408080800000000000000000000000000000000000000000000030103000000000000000000000000000000000000000000004100810000000000000000000000000000000000000000000020402050000000000000000000000000000000000000000c0c14141014000000000000000000000000000000000000020204060605060000000000000000000000000000000000008081018181c181c000000000000000000000000000000000303030507070707080000000000000000000000000000000001010141c1c20201c2000000000000000000000000000000000000505060608090609000000000000000000000000000000000000418181c1c241828000000000000000000000000000000000102030608080a070a000000000000000000000000000000000000004081c2024142c0000000000000000000000000000000000000204080a0a050b000000000000000000000000000000000000c1024282828182800000000000000000000000000000000000106090a0b0b060b0000000000000000000000000000000000008081c282c2c183000000000000000000000000000000000000203080a0a0c060c00000000000000000000000000000000004080c1020202c1c34000000000000000000000000000000010002020404090c080d00000000000000000000000000000000c1414141428303020300000000000000000000000000000030404060606060a0a090d0000000000000000000000000040810141818181818182c2c340000000000000000000102070707070707070707070b0b0e0c00000000000001c1c1c1c1c1c1c1c1c1c1c1c1c1c28282844280000000000000406060606060606060606060606060606110b00000000000141818181c1c1c1c1c1c1c1c1c1c1c1c1c1c482c0000000000010406050507060506050507070707070707120a000000008140810140c1010101818181818181818181818502301000302010003030404040404040404040404040404041805)
  | 4, 2 => (1, 58, 155, 0x20502060000000000000000000000000000002060e060e000000000000000000000000000000814200c200000000000000000000000000000018304018480000000000000000000000000000020409030a000000000000000000000000000020e1214081400000000000000000000000000004101c2c102c0000000000000000000000000000000305810600000000000000000000000000000010309030d0000000000000000000000000000004101a061a000000000000000000000000000000c14300c38000000000000000000000000000000018481078000000000000000000000000000002060e030f00000000000000000000000000000000c14042000000000000000000000000000004102038104000000000000000000000008102850687878387800000000000000000000000002070b0f10051000000000000000000000000000008121c200822000000000000000000000000000041c303c104800000000000000000000000000020506890209000000000000000000000000000030709110413000000000000000000000000000060a141c082800000000000000000000000000418242c4c14500000000000000000000000000102848608828a8000000000000000000000002080c0c0d1306150000000000000000000101416181a2228281028000000000000000002424242c343434484824540000000000000002828285048506868707050b000000000000000010306070b0c0c0e0f140a160000000000000000000020e1814161a1e20102e00000000000000000041c2014242c384050245c000000000000008201008282870708098a858b0000000000000000100000001070b0f0f110a1700000000000000000000000040a0e1c20260c2e00000000000000000000000081c383c505018580000000000000000000184058688090a0a040a0000000000000000000020607080f10101008150000000000000000000000608101a2022220e2c0000000000000000000080820344044444820580000000000000000000000820487080809038b8000000000000000000000109060b0e11120717000000000000000000000060c141e2222260e2c00000000000000000000000081c2c3c3c48185c0000000000000000000000020405058708830b8000000000000000000010304070a0a0f1208160000000000000000004060e10161620242412280000000000000000004081010202430404024540000000000000000018282828285050607048a8000000000000030404060606060a0a0a0f0b1400000000204080a0c0c0c0c0c0c16161e1e1c244081c1c1c1c1c1c1c1c1c1c1c2c2c383838483c03838383838383838383838383838385050888004060606040605040404040404040606061110a0c00000806060606060606060a0e0e0e0e241e0000000001010101010141c1c181c1c1c1c343400000002020203030303028203030303030705003030404030303040404040404040404031106)
  | 4, 3 => (6, 92, 92, 0x11011c00000000000000e131b031c000000000000d0f1319041d0000000000a0d0f1215051e000000006090b11151b061e000000001040a0f1519061f0000000050a1013151d061f001060c0e11151b1d1e091e00002080a0b11161b1c081f000000202050b121618072000000000001091115190521000000000020b14191f052100000000000030f171b0422000000000000004131b0323000000000000108161f04230000000000000020e1a0324000000000000005121b03240000000000007151d220423000000000000210191e0424000000000000006151d0325000000000000007161f03250000000000000050d1903260000000000006090d18042600000000205090d18220625000000001030508131c0626000000000010710151905260000000080d131518200625004090f11171c2022230923000061112151a1d1f1f082400000101012171b1f2007250000000000512191e20052600000000004121c1f2205260000000000007161d220427000000000000108171f042800000000000040d1b220428000000000000008161d032900000000000020b181e0429000000000030f1b202505280000000000007151c23042900000000000040a1920042a00000000002060e1a22052a00000000000060d121b042b00000000007090e141c052b0000005080b12181c24072a000000104070c12161e072b0000002040a0f141a21072b00000080b10171d1f25072a40a1015191d1f2326260a2820a0d1216171d1f24240a290080c121213191d1e20092a40c11121317191a1e200a2a20e100812131717191c0a2bf000011130e101416180a2b00000030a0f10141c20072a000000106090c121a1f072b000000005080b12171b062b00000000000050e191f042a00000000000060f191f04280000000000000010d1803290000000000000040d18032900000000000030c171e042800000000000040d171e042600000001215191a1e2206230000000050f11161a1e06240000000000a0e12171a05250000000060a0e121616062500000000004090f1417052600000000000070d14180426000000001060c1217190625000000000030a1116190526000000000020810151905260000000000000081219032500000000000010c151a04230000000000000010c1803240000000000000000a1502240000000000000060f170323000000000000007111803210000000080b0f131818061e000000000080d111616051f000000005090d101214061f000020509090e0e1012081e0000001050a0a0a0e0e071e000000000000606060a0420000000000000004060603220000000000000010707032400000000000000000070126)
  | 4, 4 => (50, 135, 78, 0x3601490000000000b0c0cc0d2400025282c303a400648007c7c90a000d0e81d25d2022000032383c0849000000b8d0e0ed0c152272c3234373a41430847008ca0b8c0c4cce01d24000000000000028014e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000393b3e034600000000ccdcf0f0111c000002b2f33363805480000a0acbc00d0e0192000000250028303205490000000090acb8c011240002227282a30320648006478849098a8b81d2400000151d202225054b)
  | 5, 1 => (1, 61, 156, 0x1010400000000000000000000000000000000003010500000000000000000000000000000000000000000000000000000000000000000000000506020600000000000000000000000000000010507030700000000000000000000000000001020708040800000000000000000000000000000020709030900000000000000000000000000000050909030a000000000000000000000000006060a0a0a050a00000000000000000000000000002060b0b040b00000000000000000000000000000050b0c030c0000000000000000000000000000003080c030d00000000000000000000000000004070b0d040d00000000000000000000000000005060b0e040e0000000000000000000000000000104090e040f00000000000000000000000000102080d0f050f00000000000000000000000000000050b0e0310000000000000000000000000000010a0f0f041000000000000000000000000000d0d0f0f0f050f000000000000000000000000002080d10100510000000000000000000000000002070d1011051100000000000000000000000000005090d110412000000000000000000000000004090c101205120000000000000000000000000040a0b10130513000000000000000000000000005060b111305140000000000000000000000000060f121214051400000000000000000000000010e1212131306150000000000000000000000f0f111113141407150000000000000000a0a0f0f0f12131414140a14000000000000000080c10101010131515150a1500000000000000003090d0f1010111415150a16000000000000000040a0a0b0e12101414160a1600000000000000001070709090a0d1012150a1700000000000000204000507060b101213160b17000000000000000030002060b12141416160a1600000000000000000000004080f10131414071700000000000000000000206070f111315150817000000000000000000003090e111515151508160000000000000000a0a0f141414141414140a1400000000000000009090d0f1110151515150a1500000000000000001060c0c0e0c0f1215150a1600000000000000005090a0b080b0d1314160a1600000000000000005090505070a080b12150a170000000000000000000000405070a0f1316071700000000000000000000004090a10141616071600000000000000000000001080b0b111414071700000000000000000000003070c0c1111150717000000000000000000004080c0c0c12151508160000000000000000b0d0d0d0d12121414140a140000000000000000b070d0d0d0d0d1111110a15000000000000000070b0c0c0c0c0c0c0c120a1500000000000060c0d0d0d0d0d0d0d0d12120c1400000070b0b0d0d0d0d0d0d0d0c0d1111110f120070a0c0c0c0c0a09060c06090c0f0f0f0f110f000080a0a0a000000050505050a0a0a0a0a1010007090b00000000000000050a0b0b0b0b0b1110800000000000000000002090b0b0b0b0b0b120f00000000000000005090a0a0a090a0a0a0a0a0d000000000060406050508050508080808080d0a000000000030303040505050505050505040d07)
  | 5, 2 => (9, 94, 93, 0x1a011a0000000000000000b0d010d80000000000000445c640c7000000000018202c34380a380000000000c14151a1b051d0000000030788098c0e030f00000c282840444c6c742078000000e0e161e262e3a0e3e0000000080e10161d1d061f0000104858d0d0f0f0f040f00000018202c48687c7c1c7c0000000000e1e323e3e0a40000000000030d101a1e052100000000004088a8e10829080000000001430446c80148800000000006121a323c0a46000000000070b141c2205230000000000000040a900192000000000000104c5c881090000000000182c3440460a460000000000d13171d2105240000000000507090e9102928000000000244c5c788c149400000000014202c3a460a4c0000000070f111619230626000040587898a8e9112041280000030303838447c8c1c980000000001818323e440a4c0000000000d101a23230525000038608109091919184118000002c3448688490901c90000000000182c4248480a4a000000000080d141f23052600000000006088d109302930000000000283c507894149c000000000101c2632460a500000000000c1017202705280000000000000068d1281948000000000002460709c10a400000000022363e4a500a5000000000012181a2326052900000000007898b90118295000000000038606c78a014a80000000001e2a363e4a0a5600000000c14161b2028062b00006880a0c0f1293948415000000444450788090981cac000000024383e3e424e0c560000e161e1e20242828082ad0f0f0f8f929294141405146c6474747c808094949428a5e2c3636363a3a3c4040145551c1c14171a1b2021270a2aa8c80000007898c10910515800000000000003c64980cac000000000001826405008540000000000000001123022b0000000000000060c1201958000000000000000309008a80000000000016223e4e0850000000000000000102202290000000000000058b91819480000000000038586c8c10a00000000222c363a48480c4ce10161a1a1e1e2223230a23485898a8a8d8d8e8f0f0512000038484c6868707c7c20940121a1c263030363e40124a000000000080c131e2005260000000000000048b90019300000000000014346c8410940000000000000001640044c000000000000007151f03260000000000000000410011280000000000010306480108c000000000000000163c0448000000000000007141c03240000000000004878a8e8211800000003044506074741884e162226263232383838143c4060c101015151819190a1f00485858909090a0a0b048f80001020203434344444208400000000000081818180846000000000000000000b0125)
  | 5, 3 => (55, 142, 94, 0x4201460000000000000000e0fc091c0000000000000363a400347000000000000e4f50d1411180000000003036383e4205470000000000b4c4d4ecf415200000000000036363c4204480000000000b4cce4ecfc152400000002a3234393a4406490000acacc8d8d8010d0c2120000002f2e3100003e3e074900000000000000ececec0d240000000000000004545024800000000000000000108052800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043014b000000000000000000000000000000000000000003a014c000000000000c4dcf50c112c000000034393c4044440649bccce4eced0505111110291ac2e3438383c3c4041410a470000c4cccce4e400f0f0212002c300033000000003b0948)
  | 6, 1 => (8, 94, 101, 0x34023400000000000000000191b021b0000000000000000b8c8d818e00000000000054686c7070147000000000020283034383a0c3a0000000001316191a1b1d061e00000090a8a8a8c8d8e0f040f0000000000485464747474187c00000000034363a3a3c3c0c3e000161b1b1c1d1d1e1e1e091e0000000000d0d0d8e8f8f830f8000000000005060748080148000000000000222a363e400a420000000000012181d2121052100000000000090b0d0e9102910000000000004c58586488148c0000000000000262c3e460846000000000000000161e2203240000000000000098e101182120000000000007078808c8c148c00000000000303e4042480a4800000000000191a1a202405250000000000b0b0c8f91128312800000000000586880849014980000000002e363e3e3e4a0c4c00000181b1b1b1b1e21250825000000000000b8d0e90918293000000000000007888889010980000000003e40444446480c4a0001b20202123232323230923000000000111111121212031200000000000064849494941494000000000002c3a444a4a0a4c0000000000017202426260526000000000000b8d9092938293800000000000606c70849c14a000000000000003038485008500000000000000001b2327032900000000000000c1093140214800000000000848c98a0a014a0000000000003a484a50520a52000000000001e1f1f2529052a0000000000d8d8f12139503150000000000006c7c9498a414ac000000000384048484e540c56000001d20202328282a2a082a0000000000e9013941414031580000000008094a4a4a4a418ac000003a4a5052525252521055f222628282828282828280b28d919193131494949494948594808c888c8c909ca4a4a4a428a80404836404e4e5050505414540220000002300222626290a2b000000000000f101093950295800000000070788494a4a818a800000000000003a4244500856000000000000000001621022b000000000000000000b0f0115000000000000505c6480a014a00000000000000002a2e4a0652000000000000000151d200329000000000000a0c0f1212029400000000646480809090901c9aa32343440404044464646164761919191b1e21232424240b240000b8c8c8d8f911192120492800000585c6074848c8c9420940000000000000343e4248084c00000000000191a1c222505260000000000b8c8e1012928312800000000000006074788c109800000000000000000223c044c00000000000000000111b02250000000000007890a0e11829180000000000000004048800c900000000000000002030360648000000000000f13191f1f052300000000a0a0d8d8f8f8f8390c05054546c6c6c787878782c7a22828282a2a2c34343434163e01214141414141414141b0a1f008890a8a8a8a8a8a8d8d850f0000004454545454545454207c0000000260028282828280e420000000000000001212120323)
  | 6, 2 => (51, 144, 94, 0x430145000000000000000000000000000000000000000424502460000000000000001050c091c00000000000003f434503470000000000fd050d19181518000000000004243444404470000000000f0f4f50d0c152000000003939393d45460648000000000000010d110c0d2400000000000003e4242034b00000000000000ecf8f00d3400000000000000000460149000000000000011515140d24000000042434544464606480000000000f90cf1111415280000000000000000042014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004043024c00000000000001051d1c0d2c000003c3c43434747470749f0f4f50d0d0d051119182918000393c3c3c3d3d3d41084a0000000000e8f0f0ecf01530000393a000000003d44084800000000000000f4f4f80d240000000003c3c3c3e4405490000000000e8e8f4f4f415240000000000000003b3c024b)
  | 7, 1 => (44, 143, 87, 0x11405180000000000022222301a300000000000044454503470000000000868a8c8c088e0000000111191915181518000000000220022a302238000000000000000000000000000000000008a90049000000000000111111c0d24000000000222222a28225004545464500004647084800008c8c000000008a0e920000000000000001180524000000000002323a381a4000000000000000046014a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128052c0000000000000002580a58000000000000000000000000000000000009696049800000000000001292c092c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000920296000000000000011d2009300000000000024242481a6000000004749494949054b0000000090909090900a9718000000000119191825200000000000023a3a381a50000474747000000470748868c8c0000008c8c8e129000000000000000011c05240000000000000002400a4800000000000004647024900000000000000000000000000000000000000000000000000000000000000000000000000000000046014600000000000000000000000000000000000000000000000000000000021a201230000000000004343430344)
  | _, _ => (0, 0, 0, 0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_1_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩
theorem layer1_1 : verifyStage (stages 1 1) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 1) (F 1 0) 4 rfl (every_append 4 (every_zero (RO 1 0)) v1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_2_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩
theorem layer1_2 : verifyStage (stages 1 2) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 2) (F 1 1) 8 rfl (every_append 8 (every_zero (RO 1 1)) v1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_3_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer1_3 : verifyStage (stages 1 3) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 3) (F 1 2) 16 rfl (every_append 16 (every_zero (RO 1 2)) v1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_4_0 : Holds (everyFrom (RO 1 3) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer1_4 : verifyStage (stages 1 4) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 4) (F 1 3) 32 rfl (every_append 32 (every_zero (RO 1 3)) v1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_5_0 : Holds (everyFrom (RO 1 4) 0 58 = true) := ⟨by decide +kernel⟩
theorem layer1_5 : verifyStage (stages 1 5) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 5) (F 1 4) 58 rfl (every_append 58 (every_zero (RO 1 4)) v1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_6_0 : Holds (everyFrom (RO 1 5) 0 99 = true) := ⟨by decide +kernel⟩
theorem layer1_6 : verifyStage (stages 1 6) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 6) (F 1 5) 99 rfl (every_append 99 (every_zero (RO 1 5)) v1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_7_0 : Holds (everyFrom (RO 1 6) 0 154 = true) := ⟨by decide +kernel⟩
theorem layer1_7 : verifyStage (stages 1 7) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 7) (F 1 6) 154 rfl (every_append 154 (every_zero (RO 1 6)) v1_7_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_1_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem layer2_1 : verifyStage (stages 2 1) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 1) (F 2 0) 8 rfl (every_append 8 (every_zero (RO 2 0)) v2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_2_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer2_2 : verifyStage (stages 2 2) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 2) (F 2 1) 16 rfl (every_append 16 (every_zero (RO 2 1)) v2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_3_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer2_3 : verifyStage (stages 2 3) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 3) (F 2 2) 32 rfl (every_append 32 (every_zero (RO 2 2)) v2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_4_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩
theorem layer2_4 : verifyStage (stages 2 4) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 4) (F 2 3) 58 rfl (every_append 58 (every_zero (RO 2 3)) v2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_5_0 : Holds (everyFrom (RO 2 4) 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_5_40 : Holds (everyFrom (RO 2 4) 40 48 = true) := ⟨by decide +kernel⟩
theorem layer2_5 : verifyStage (stages 2 5) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 5) (F 2 4) 88 rfl (every_append 88 (every_append 40 (every_zero (RO 2 4)) v2_5_0.out rfl) v2_5_40.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_6_0 : Holds (everyFrom (RO 2 5) 0 131 = true) := ⟨by decide +kernel⟩
theorem layer2_6 : verifyStage (stages 2 6) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 6) (F 2 5) 131 rfl (every_append 131 (every_zero (RO 2 5)) v2_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_1_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer3_1 : verifyStage (stages 3 1) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 1) (F 3 0) 16 rfl (every_append 16 (every_zero (RO 3 0)) v3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_2_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer3_2 : verifyStage (stages 3 2) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 2) (F 3 1) 32 rfl (every_append 32 (every_zero (RO 3 1)) v3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_3_0 : Holds (everyFrom (RO 3 2) 0 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_3_35 : Holds (everyFrom (RO 3 2) 35 24 = true) := ⟨by decide +kernel⟩
theorem layer3_3 : verifyStage (stages 3 3) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 3) (F 3 2) 59 rfl (every_append 59 (every_append 35 (every_zero (RO 3 2)) v3_3_0.out rfl) v3_3_35.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_0 : Holds (everyFrom (RO 3 3) 0 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_45 : Holds (everyFrom (RO 3 3) 45 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_80 : Holds (everyFrom (RO 3 3) 80 18 = true) := ⟨by decide +kernel⟩
theorem layer3_4 : verifyStage (stages 3 4) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 4) (F 3 3) 98 rfl (every_append 98 (every_append 80 (every_append 45 (every_zero (RO 3 3)) v3_4_0.out rfl) v3_4_45.out rfl) v3_4_80.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_5_0 : Holds (everyFrom (RO 3 4) 0 144 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_5_144 : Holds (everyFrom (RO 3 4) 144 5 = true) := ⟨by decide +kernel⟩
theorem layer3_5 : verifyStage (stages 3 5) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 5) (F 3 4) 149 rfl (every_append 149 (every_append 144 (every_zero (RO 3 4)) v3_5_0.out rfl) v3_5_144.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_1_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer4_1 : verifyStage (stages 4 1) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 1) (F 4 0) 32 rfl (every_append 32 (every_zero (RO 4 0)) v4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_2_0 : Holds (everyFrom (RO 4 1) 0 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_2_26 : Holds (everyFrom (RO 4 1) 26 32 = true) := ⟨by decide +kernel⟩
theorem layer4_2 : verifyStage (stages 4 2) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 2) (F 4 1) 58 rfl (every_append 58 (every_append 26 (every_zero (RO 4 1)) v4_2_0.out rfl) v4_2_26.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_0 : Holds (everyFrom (RO 4 2) 0 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_43 : Holds (everyFrom (RO 4 2) 43 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_67 : Holds (everyFrom (RO 4 2) 67 25 = true) := ⟨by decide +kernel⟩
theorem layer4_3 : verifyStage (stages 4 3) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 3) (F 4 2) 92 rfl (every_append 92 (every_append 67 (every_append 43 (every_zero (RO 4 2)) v4_3_0.out rfl) v4_3_43.out rfl) v4_3_67.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_4_0 : Holds (everyFrom (RO 4 3) 0 135 = true) := ⟨by decide +kernel⟩
theorem layer4_4 : verifyStage (stages 4 4) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 4) (F 4 3) 135 rfl (every_append 135 (every_zero (RO 4 3)) v4_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_1_0 : Holds (everyFrom (RO 5 0) 0 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_1_25 : Holds (everyFrom (RO 5 0) 25 36 = true) := ⟨by decide +kernel⟩
theorem layer5_1 : verifyStage (stages 5 1) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 1) (F 5 0) 61 rfl (every_append 61 (every_append 25 (every_zero (RO 5 0)) v5_1_0.out rfl) v5_1_25.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_0 : Holds (everyFrom (RO 5 1) 0 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_44 : Holds (everyFrom (RO 5 1) 44 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_68 : Holds (everyFrom (RO 5 1) 68 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_92 : Holds (everyFrom (RO 5 1) 92 2 = true) := ⟨by decide +kernel⟩
theorem layer5_2 : verifyStage (stages 5 2) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 2) (F 5 1) 94 rfl (every_append 94 (every_append 92 (every_append 68 (every_append 44 (every_zero (RO 5 1)) v5_2_0.out rfl) v5_2_44.out rfl) v5_2_68.out rfl) v5_2_92.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_3_0 : Holds (everyFrom (RO 5 2) 0 140 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_3_140 : Holds (everyFrom (RO 5 2) 140 2 = true) := ⟨by decide +kernel⟩
theorem layer5_3 : verifyStage (stages 5 3) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 3) (F 5 2) 142 rfl (every_append 142 (every_append 140 (every_zero (RO 5 2)) v5_3_0.out rfl) v5_3_140.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_0 : Holds (everyFrom (RO 6 0) 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_42 : Holds (everyFrom (RO 6 0) 42 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_63 : Holds (everyFrom (RO 6 0) 63 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_87 : Holds (everyFrom (RO 6 0) 87 7 = true) := ⟨by decide +kernel⟩
theorem layer6_1 : verifyStage (stages 6 1) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 1) (F 6 0) 94 rfl (every_append 94 (every_append 87 (every_append 63 (every_append 42 (every_zero (RO 6 0)) v6_1_0.out rfl) v6_1_42.out rfl) v6_1_63.out rfl) v6_1_87.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_2_0 : Holds (everyFrom (RO 6 1) 0 138 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_2_138 : Holds (everyFrom (RO 6 1) 138 6 = true) := ⟨by decide +kernel⟩
theorem layer6_2 : verifyStage (stages 6 2) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 2) (F 6 1) 144 rfl (every_append 144 (every_append 138 (every_zero (RO 6 1)) v6_2_0.out rfl) v6_2_138.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v7_1_0 : Holds (everyFrom (RO 7 0) 0 143 = true) := ⟨by decide +kernel⟩
theorem layer7_1 : verifyStage (stages 7 1) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 1) (F 7 0) 143 rfl (every_append 143 (every_zero (RO 7 0)) v7_1_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer1_1
  · exact layer1_2
  · exact layer1_3
  · exact layer1_4
  · exact layer1_5
  · exact layer1_6
  · exact layer1_7
  · rfl

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer2_1
  · exact layer2_2
  · exact layer2_3
  · exact layer2_4
  · exact layer2_5
  · exact layer2_6
  · rfl
  · rfl

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer3_1
  · exact layer3_2
  · exact layer3_3
  · exact layer3_4
  · exact layer3_5
  · rfl
  · rfl
  · rfl

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer4_1
  · exact layer4_2
  · exact layer4_3
  · exact layer4_4
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer5_1
  · exact layer5_2
  · exact layer5_3
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer6_1
  · exact layer6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7

def rawBound : ℕ → ℕ → ℕ → ℕ
  | 152, 143, 1 => 512
  | 152, 143, 2 => 512
  | 152, 143, 3 => 512
  | 152, 143, 4 => 512
  | 152, 143, 5 => 512
  | 152, 143, 6 => 512
  | 152, 143, 7 => 512
  | 152, 144, 1 => 512
  | 152, 144, 2 => 512
  | 152, 144, 3 => 512
  | 152, 144, 4 => 512
  | 152, 144, 5 => 512
  | 152, 144, 6 => 512
  | 152, 144, 7 => 512
  | 152, 145, 1 => 18
  | 152, 145, 2 => 58
  | 152, 145, 3 => 82
  | 152, 145, 4 => 114
  | 152, 145, 5 => 133
  | 152, 145, 6 => 140
  | 152, 145, 7 => 143
  | 152, 146, 1 => 16
  | 152, 146, 2 => 51
  | 152, 146, 3 => 78
  | 152, 146, 4 => 108
  | 152, 146, 5 => 127
  | 152, 146, 6 => 138
  | 152, 146, 7 => 142
  | 152, 147, 1 => 14
  | 152, 147, 2 => 47
  | 152, 147, 3 => 70
  | 152, 147, 4 => 102
  | 152, 147, 5 => 123
  | 152, 147, 6 => 136
  | 152, 147, 7 => 142
  | 152, 148, 1 => 12
  | 152, 148, 2 => 44
  | 152, 148, 3 => 67
  | 152, 148, 4 => 98
  | 152, 148, 5 => 121
  | 152, 148, 6 => 134
  | 152, 148, 7 => 142
  | 152, 149, 1 => 11
  | 152, 149, 2 => 40
  | 152, 149, 3 => 63
  | 152, 149, 4 => 96
  | 152, 149, 5 => 117
  | 152, 149, 6 => 130
  | 152, 149, 7 => 142
  | 152, 150, 1 => 9
  | 152, 150, 2 => 38
  | 152, 150, 3 => 60
  | 152, 150, 4 => 92
  | 152, 150, 5 => 114
  | 152, 150, 6 => 128
  | 152, 150, 7 => 141
  | 152, 151, 1 => 8
  | 152, 151, 2 => 36
  | 152, 151, 3 => 58
  | 152, 151, 4 => 90
  | 152, 151, 5 => 111
  | 152, 151, 6 => 128
  | 152, 151, 7 => 140
  | 153, 143, 1 => 23
  | 153, 143, 2 => 66
  | 153, 143, 3 => 100
  | 153, 143, 4 => 125
  | 153, 143, 5 => 137
  | 153, 143, 6 => 140
  | 153, 143, 7 => 142
  | 153, 144, 1 => 19
  | 153, 144, 2 => 62
  | 153, 144, 3 => 94
  | 153, 144, 4 => 119
  | 153, 144, 5 => 134
  | 153, 144, 6 => 138
  | 153, 144, 7 => 141
  | 153, 145, 1 => 16
  | 153, 145, 2 => 54
  | 153, 145, 3 => 82
  | 153, 145, 4 => 114
  | 153, 145, 5 => 127
  | 153, 145, 6 => 137
  | 153, 145, 7 => 141
  | 153, 146, 1 => 13
  | 153, 146, 2 => 50
  | 153, 146, 3 => 75
  | 153, 146, 4 => 106
  | 153, 146, 5 => 124
  | 153, 146, 6 => 136
  | 153, 146, 7 => 141
  | 153, 147, 1 => 12
  | 153, 147, 2 => 46
  | 153, 147, 3 => 68
  | 153, 147, 4 => 101
  | 153, 147, 5 => 122
  | 153, 147, 6 => 134
  | 153, 147, 7 => 141
  | 153, 148, 1 => 10
  | 153, 148, 2 => 42
  | 153, 148, 3 => 65
  | 153, 148, 4 => 97
  | 153, 148, 5 => 118
  | 153, 148, 6 => 130
  | 153, 148, 7 => 141
  | 153, 149, 1 => 8
  | 153, 149, 2 => 39
  | 153, 149, 3 => 62
  | 153, 149, 4 => 94
  | 153, 149, 5 => 116
  | 153, 149, 6 => 128
  | 153, 149, 7 => 141
  | 153, 150, 1 => 7
  | 153, 150, 2 => 36
  | 153, 150, 3 => 59
  | 153, 150, 4 => 91
  | 153, 150, 5 => 113
  | 153, 150, 6 => 128
  | 153, 150, 7 => 140
  | 153, 151, 1 => 6
  | 153, 151, 2 => 34
  | 153, 151, 3 => 56
  | 153, 151, 4 => 88
  | 153, 151, 5 => 110
  | 153, 151, 6 => 127
  | 153, 151, 7 => 139
  | 153, 152, 1 => 6
  | 153, 152, 2 => 32
  | 153, 152, 3 => 53
  | 153, 152, 4 => 85
  | 153, 152, 5 => 108
  | 153, 152, 6 => 127
  | 153, 152, 7 => 139
  | _, _, _ => 0

def cutAb : ℕ → ℕ → ℕ → ℕ
  | 152, 143, 1 => 163
  | 152, 143, 2 => 163
  | 152, 143, 3 => 163
  | 152, 143, 4 => 163
  | 152, 143, 5 => 163
  | 152, 143, 6 => 163
  | 152, 143, 7 => 163
  | 152, 144, 1 => 166
  | 152, 144, 2 => 166
  | 152, 144, 3 => 166
  | 152, 144, 4 => 166
  | 152, 144, 5 => 166
  | 152, 144, 6 => 166
  | 152, 144, 7 => 166
  | 152, 145, 1 => 216
  | 152, 145, 2 => 168
  | 152, 145, 3 => 186
  | 152, 145, 4 => 186
  | 152, 145, 5 => 201
  | 152, 145, 6 => 200
  | 152, 145, 7 => 166
  | 152, 146, 1 => 210
  | 152, 146, 2 => 166
  | 152, 146, 3 => 186
  | 152, 146, 4 => 186
  | 152, 146, 5 => 199
  | 152, 146, 6 => 198
  | 152, 146, 7 => 163
  | 152, 147, 1 => 214
  | 152, 147, 2 => 166
  | 152, 147, 3 => 182
  | 152, 147, 4 => 182
  | 152, 147, 5 => 197
  | 152, 147, 6 => 197
  | 152, 147, 7 => 198
  | 152, 148, 1 => 208
  | 152, 148, 2 => 171
  | 152, 148, 3 => 185
  | 152, 148, 4 => 181
  | 152, 148, 5 => 197
  | 152, 148, 6 => 199
  | 152, 148, 7 => 198
  | 152, 149, 1 => 207
  | 152, 149, 2 => 172
  | 152, 149, 3 => 205
  | 152, 149, 4 => 183
  | 152, 149, 5 => 191
  | 152, 149, 6 => 197
  | 152, 149, 7 => 200
  | 152, 150, 1 => 211
  | 152, 150, 2 => 182
  | 152, 150, 3 => 204
  | 152, 150, 4 => 180
  | 152, 150, 5 => 189
  | 152, 150, 6 => 183
  | 152, 150, 7 => 198
  | 152, 151, 1 => 210
  | 152, 151, 2 => 160
  | 152, 151, 3 => 203
  | 152, 151, 4 => 181
  | 152, 151, 5 => 191
  | 152, 151, 6 => 191
  | 152, 151, 7 => 189
  | 153, 143, 1 => 217
  | 153, 143, 2 => 182
  | 153, 143, 3 => 182
  | 153, 143, 4 => 185
  | 153, 143, 5 => 187
  | 153, 143, 6 => 187
  | 153, 143, 7 => 165
  | 153, 144, 1 => 217
  | 153, 144, 2 => 182
  | 153, 144, 3 => 182
  | 153, 144, 4 => 183
  | 153, 144, 5 => 186
  | 153, 144, 6 => 202
  | 153, 144, 7 => 166
  | 153, 145, 1 => 212
  | 153, 145, 2 => 167
  | 153, 145, 3 => 186
  | 153, 145, 4 => 186
  | 153, 145, 5 => 188
  | 153, 145, 6 => 200
  | 153, 145, 7 => 166
  | 153, 146, 1 => 205
  | 153, 146, 2 => 167
  | 153, 146, 3 => 185
  | 153, 146, 4 => 181
  | 153, 146, 5 => 199
  | 153, 146, 6 => 199
  | 153, 146, 7 => 184
  | 153, 147, 1 => 210
  | 153, 147, 2 => 167
  | 153, 147, 3 => 184
  | 153, 147, 4 => 181
  | 153, 147, 5 => 198
  | 153, 147, 6 => 197
  | 153, 147, 7 => 201
  | 153, 148, 1 => 210
  | 153, 148, 2 => 164
  | 153, 148, 3 => 208
  | 153, 148, 4 => 180
  | 153, 148, 5 => 198
  | 153, 148, 6 => 182
  | 153, 148, 7 => 201
  | 153, 149, 1 => 204
  | 153, 149, 2 => 170
  | 153, 149, 3 => 207
  | 153, 149, 4 => 180
  | 153, 149, 5 => 196
  | 153, 149, 6 => 181
  | 153, 149, 7 => 201
  | 153, 150, 1 => 207
  | 153, 150, 2 => 170
  | 153, 150, 3 => 207
  | 153, 150, 4 => 188
  | 153, 150, 5 => 195
  | 153, 150, 6 => 194
  | 153, 150, 7 => 199
  | 153, 151, 1 => 208
  | 153, 151, 2 => 171
  | 153, 151, 3 => 208
  | 153, 151, 4 => 179
  | 153, 151, 5 => 192
  | 153, 151, 6 => 190
  | 153, 151, 7 => 190
  | 153, 152, 1 => 210
  | 153, 152, 2 => 160
  | 153, 152, 3 => 204
  | 153, 152, 4 => 181
  | 153, 152, 5 => 190
  | 153, 152, 6 => 195
  | 153, 152, 7 => 190
  | _, _, _ => 0

/-- The two translates of the eight-element set share a window of width `b`.
The second translate ends only `N - b` below the first translate's starting point. -/
def bellAb (N r b m : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 i + max i (expand 8 j) ≤ m + N then
      let lo0 := max (expand 8 i - i) (b - (i-j))
      let lo1 := max (expand 8 j) (i - (N-b)) - j
      if lo0 + lo1 ≤ b then
        minFrom (fun d => certified stages r (8-r) i d +
          certified stages r (8-r) j (b-d)) lo0 (b-lo1+1-lo0)
      else 512
    else 512) (m-256) (m/2+1-(m-256))

def rankCheck (N b k : ℕ) : Bool :=
  decide (cutAb N b (k+1) ≤ 512 ∧ rawBound N b (k+1) ≤ bellAb N (k+1) b (cutAb N b (k+1)))

theorem rankCheck_sound {N b r : ℕ} (h : every (rankCheck N b) 7 = true)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    cutAb N b r ≤ 512 ∧ rawBound N b r ≤ bellAb N r b (cutAb N b r) := by
  have e := every_spec h (i := r-1) (by omega)
  unfold rankCheck at e
  rw [show r-1+1 = r by omega] at e
  exact of_decide_eq_true e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_143 : Holds (every (rankCheck 152 143) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_144 : Holds (every (rankCheck 152 144) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_145 : Holds (every (rankCheck 152 145) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_146 : Holds (every (rankCheck 152 146) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_147 : Holds (every (rankCheck 152 147) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_148 : Holds (every (rankCheck 152 148) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_149 : Holds (every (rankCheck 152 149) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_150 : Holds (every (rankCheck 152 150) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_152_151 : Holds (every (rankCheck 152 151) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_143 : Holds (every (rankCheck 153 143) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_144 : Holds (every (rankCheck 153 144) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_145 : Holds (every (rankCheck 153 145) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_146 : Holds (every (rankCheck 153 146) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_147 : Holds (every (rankCheck 153 147) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_148 : Holds (every (rankCheck 153 148) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_149 : Holds (every (rankCheck 153 149) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_150 : Holds (every (rankCheck 153 150) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_151 : Holds (every (rankCheck 153 151) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rank_153_152 : Holds (every (rankCheck 153 152) 7 = true) := ⟨by decide +kernel⟩

theorem boundAb_certified {N b r : ℕ} (hn1 : 152 ≤ N) (hn2 : N ≤ 153)
    (hb1 : 143 ≤ b) (hb2 : b < N) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    cutAb N b r ≤ 512 ∧ rawBound N b r ≤ bellAb N r b (cutAb N b r) := by
  interval_cases N
  · interval_cases b
    · exact rankCheck_sound rank_152_143.out hr1 hr7
    · exact rankCheck_sound rank_152_144.out hr1 hr7
    · exact rankCheck_sound rank_152_145.out hr1 hr7
    · exact rankCheck_sound rank_152_146.out hr1 hr7
    · exact rankCheck_sound rank_152_147.out hr1 hr7
    · exact rankCheck_sound rank_152_148.out hr1 hr7
    · exact rankCheck_sound rank_152_149.out hr1 hr7
    · exact rankCheck_sound rank_152_150.out hr1 hr7
    · exact rankCheck_sound rank_152_151.out hr1 hr7
  · interval_cases b
    · exact rankCheck_sound rank_153_143.out hr1 hr7
    · exact rankCheck_sound rank_153_144.out hr1 hr7
    · exact rankCheck_sound rank_153_145.out hr1 hr7
    · exact rankCheck_sound rank_153_146.out hr1 hr7
    · exact rankCheck_sound rank_153_147.out hr1 hr7
    · exact rankCheck_sound rank_153_148.out hr1 hr7
    · exact rankCheck_sound rank_153_149.out hr1 hr7
    · exact rankCheck_sound rank_153_150.out hr1 hr7
    · exact rankCheck_sound rank_153_151.out hr1 hr7
    · exact rankCheck_sound rank_153_152.out hr1 hr7

theorem distinct_subset {A B : Finset ℕ} {N : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hBA : B ⊆ A) :
    Erdos1.IsSumDistinctSet B N := by
  refine ⟨hBA.trans h.1, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
  apply Subtype.ext
  have hEq := @h.2
    ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ heq
  exact congrArg (fun U : ↥A.powerset => U.val) hEq

theorem bound_ab_on_subset {A B : Finset ℕ} {N b : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (ha_mem : N ∈ A)
    (hn1 : 152 ≤ N) (hn2 : N ≤ 153) (hb1 : 143 ≤ b) (hb2 : b < N)
    (hb_all : ∀ x ∈ A.erase N, x ≤ b) (hB : B ⊆ A.erase N)
    (hne : B.Nonempty) (hr7 : B.card ≤ 7) :
    rawBound N b B.card ≤ B.max' hne := by
  let r := B.card
  have hr1 : 1 ≤ r := card_pos.mpr hne
  let m := cutAb N b r
  have hcert := boundAb_certified hn1 hn2 hb1 hb2 hr1 hr7
  have hm512 : m ≤ 512 := hcert.1
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm512)
  let A' := A.erase N
  have hA' := distinct_subset h (erase_subset N A)
  have ha' : N ∉ A' := notMem_erase N A
  have hins : insert N A' = A := insert_erase ha_mem
  have hcA' : A'.card = 8 := by simp [A', card_erase_of_mem ha_mem, hc]
  have hsplit : ∀ s : ℤ, rank A s = rank A' s + rank A' (s - N) := by
    intro s
    rw [← hins, rank_insert ha']
  let i := rank A' t
  let j := rank A' (t - N)
  have hi256 : i ≤ 256 := by
    have hle := rank_le A' t
    rw [hcA'] at hle
    exact hle
  have hji : j ≤ i := rank_mono A' (by omega)
  have hij : i + j = m := (hsplit t).symm.trans ht
  have hga0 : expand 8 i ≤ rank A' (t + (N : ℤ)) := by
    have h0 := growth A' N (fun x hx ↦ (mem_Icc.mp (h.1 (mem_of_mem_erase hx))).2) (by omega) t
    rwa [hcA'] at h0
  have hga1 : expand 8 j ≤ i := by
    have h1 := growth A' N (fun x hx ↦ (mem_Icc.mp (h.1 (mem_of_mem_erase hx))).2) (by omega) (t - N)
    rwa [hcA', show t - (N : ℤ) + (N : ℤ) = t by omega] at h1
  have hw_a : expand 8 i + max i (expand 8 j) ≤ m + N := by
    rw [max_eq_left hga1]
    have hwin := window h t N
    rw [hsplit (t + (N : ℤ)), ht, show t + (N : ℤ) - N = t by omega] at hwin
    exact (Nat.add_le_add_right hga0 i).trans hwin
  let i' := rank A' (t + b)
  let j' := rank A' (t + b - N)
  have hgb0 : expand 8 i ≤ i' := by
    have h0 := growth A' b hb_all (by omega) t
    rwa [hcA'] at h0
  have hgb1 : expand 8 j ≤ j' := by
    have h1 := growth A' b hb_all (by omega) (t - N)
    rwa [hcA', show t - (N : ℤ) + b = t + b - N by ring] at h1
  have hi' : i ≤ i' := rank_mono A' (by omega)
  have hj' : j ≤ j' := rank_mono A' (by omega)
  have hj'i : j' ≤ i := rank_mono A' (by omega)
  have hgap : i ≤ j' + (N-b) := by
    have hw := window hA' (t + b - N) (N-b)
    rwa [show t + (b : ℤ) - N + ((N-b : ℕ) : ℤ) = t by omega] at hw
  have hw_b : i' + j' ≤ i + j + b := by
    have hwin := window h t b
    rwa [hsplit (t+b), ht, ← hij] at hwin
  let d1 := j'-j
  let d0 := b-d1
  let lo0 := max (expand 8 i - i) (b-(i-j))
  let lo1 := max (expand 8 j) (i-(N-b))-j
  have hd1 : d1 ≤ b := by dsimp [d1]; omega
  have hd0lo : lo0 ≤ d0 := by dsimp [lo0, d0, d1]; omega
  have hd1lo : lo1 ≤ d1 := by dsimp [lo1, d1]; omega
  have hlo : lo0 + lo1 ≤ b := by dsimp [d0] at hd0lo; omega
  let P' := A' \ B
  have hU' : P' ∪ B = A' := sdiff_union_of_subset hB
  have hP'card : P'.card = 8-r := by rw [card_sdiff_of_subset hB, hcA']
  let w := B.max' hne
  have hw_le_b : w ≤ b := hb_all w (hB (max'_mem B hne))
  have hP'_le_b : ∀ x ∈ P', x ≤ b := fun x hx ↦ hb_all x (mem_sdiff.mp hx).1
  have he0 := envelope_sound P' B disjoint_sdiff_self_left r w b rfl (by omega)
    (fun x hx ↦ le_max' B x hx) hw_le_b hP'_le_b (by rw [hU', hcA']; decide) t d0
    (by rw [hU']; change i' ≤ i + d0; dsimp [d0, d1]; omega)
  have he1 := envelope_sound P' B disjoint_sdiff_self_left r w b rfl (by omega)
    (fun x hx ↦ le_max' B x hx) hw_le_b hP'_le_b (by rw [hU', hcA']; decide) (t-N) (b-d0)
    (by rw [hU', show t - (N : ℤ) + b = t + b - N by ring]
        change j' ≤ j + (b-d0)
        dsimp [d0, d1]
        omega)
  rw [hU', hP'card] at he0 he1
  rw [show t - (N : ℤ) + w = t + w - N by ring] at he1
  have hc0 := certified_le stages r (8-r) i d0 (by omega) (verified r hr1 (by omega))
  have hc1 := certified_le stages r (8-r) j (b-d0) (by omega) (verified r hr1 (by omega))
  have hw_w : rank A' (t + w) + rank A' (t + w - N) ≤ i + j + w := by
    have hwin := window h t w
    rwa [hsplit (t+w), ht, ← hij] at hwin
  have hsum_le_w : certified stages r (8-r) i d0 + certified stages r (8-r) j (b-d0) ≤ w := by
    change envelope r (8-r) i d0 + i ≤ rank A' (t + w) at he0
    change envelope r (8-r) j (b-d0) + j ≤ rank A' (t + w - N) at he1
    omega
  have hbell_le : bellAb N r b m ≤ w := by
    unfold bellAb
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    rw [show m-j = i by omega, if_pos hw_a]
    change (if lo0 + lo1 ≤ b then minFrom _ lo0 (b-lo1+1-lo0) else 512) ≤ w
    rw [if_pos hlo]
    exact (minFrom_le _ _ _ d0 hd0lo (by dsimp [d0]; omega)).trans hsum_le_w
  exact hcert.2.trans hbell_le

/-- The rank bound never needs to exceed the known second-largest element. -/
def rb (N b r : ℕ) : ℕ :=
  if r = 8 then b else min b (rawBound N b r)

theorem rb_le (N b r : ℕ) : rb N b r ≤ b := by
  unfold rb
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem rank_context {A : Finset ℕ} {N b : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hm : N ∈ A)
    (hn1 : 152 ≤ N) (hn2 : N ≤ 153) (hb1 : 143 ≤ b) (hb2 : b < N)
    (hb_mem : b ∈ A.erase N) (hb_all : ∀ x ∈ A.erase N, x ≤ b) :
    Ctx A N (rb N b) := by
  refine ⟨h, hc, by omega, ?_⟩
  intro B hBA hne h8
  by_cases hmB : N ∈ B
  · exact (rb_le _ _ _).trans (hb2.le.trans (le_max' B N hmB))
  have hsub : B ⊆ A.erase N := fun x hx =>
    mem_erase.mpr ⟨fun he => hmB (he ▸ hx), hBA hx⟩
  by_cases hcard : B.card = 8
  · have hc' : (A.erase N).card = 8 := by rw [card_erase_of_mem hm, hc]
    have heq : B = A.erase N := eq_of_subset_of_card_le hsub (by omega)
    have hbB : b ∈ B := by simpa only [heq] using hb_mem
    exact (rb_le _ _ _).trans (le_max' B b hbB)
  · have hraw := bound_ab_on_subset h hc hm hn1 hn2 hb1 hb2 hb_all hsub hne (by omega)
    have hle : rb N b B.card ≤ rawBound N b B.card := by
      simpa only [rb, if_neg hcard] using min_le_right b (rawBound N b B.card)
    exact hle.trans hraw

noncomputable def five (N b : ℕ) : ℕ → ℕ → Bool → Bool :=
  k5 (2 ^ rb N b 1) (2 ^ rb N b 2) (2 ^ rb N b 3) (2 ^ rb N b 4) (2 ^ rb N b 5)

theorem five_complete {A : Finset ℕ} {N b : ℕ} (c : Ctx A N (rb N b)) :
    Complete A 5 (five N b) := k5_complete c

def afterTwo (N b : ℕ) : ℕ := fcommon (fcommon F0 (2 ^ N)) (2 ^ b)
def afterThree (N b a : ℕ) : ℕ := fcommon (afterTwo N b) (2 ^ a)

def Between (p : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → p n

theorem one {p : ℕ → Prop} {n : ℕ} (h : p n) : Between p n (n + 1) := by
  intro j hj hlt
  obtain rfl : j = n := by omega
  exact h

theorem join {p : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : Between p lo mid) (h2 : Between p mid hi) : Between p lo hi := by
  intro n hlo hhi
  by_cases hm : n < mid
  · exact h1 n hlo hm
  · exact h2 n (by omega) hhi

theorem emptyInterval (p : ℕ → Prop) (n : ℕ) : Between p n n := by
  intro _ hlo hhi
  omega

def RejectFourth (N b a d : ℕ) : Prop :=
  ∀ A, Ctx A N (rb N b) → (afterThree N b a).testBit (1450+d) = true →
    ¬ St A 5 d (fcommon (afterThree N b a) (2 ^ d))

noncomputable def checkFourth (N b a lo hi : ℕ) : Bool :=
  levelK (five N b) (2 ^ lo) (2 ^ hi) (afterThree N b a) false

theorem fourth {N b a lo hi : ℕ} (h : checkFourth N b a lo hi = false) :
    Between (RejectFourth N b a) lo hi := by
  intro d hlo hhi A c hbit hst
  have e := range_true (five_complete c) (k5_mono _ _ _ _ _) hlo hhi hbit hst false
  exact Bool.false_ne_true (h.symm.trans e)

def RejectThird (N b a : ℕ) : Prop := ∀ A, Ctx A N (rb N b) → ¬ St A 6 a (afterThree N b a)

theorem third {N b a : ℕ} (h : Between (RejectFourth N b a) (rb N b 6) a) : RejectThird N b a := by
  intro A c hs
  obtain ⟨d, hlo, hhi, hbit, hst⟩ := st_step c (j := 5) (by decide) hs
  exact h d hlo hhi A c hbit hst

def RejectSecond (N b : ℕ) : Prop := ∀ A, Ctx A N (rb N b) → ¬ St A 7 b (afterTwo N b)

theorem second {N b : ℕ} (h : Between (RejectThird N b) (rb N b 7) b) : RejectSecond N b := by
  intro A c hs
  obtain ⟨a, hlo, hhi, _, hst⟩ := st_step c (j := 6) (by decide) hs
  exact h a hlo hhi A c hst

/- The following intervals exhaust the possible fourth-largest elements. -/
theorem second_152_143 : RejectSecond 152 143 :=
  second (emptyInterval (RejectThird 152 143) 143)

theorem second_152_144 : RejectSecond 152 144 :=
  second (emptyInterval (RejectThird 152 144) 144)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_145_143_140 : Holds (checkFourth 152 145 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_152_145_143 : RejectThird 152 145 143 :=
  third (fourth chunk_152_145_143_140.out)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_145_144_140 : Holds (checkFourth 152 145 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_145_144_143 : Holds (checkFourth 152 145 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_152_145_144 : RejectThird 152 145 144 :=
  third (join (fourth chunk_152_145_144_140.out) (fourth chunk_152_145_144_143.out))

theorem second_152_145 : RejectSecond 152 145 :=
  second (join (one third_152_145_143) (one third_152_145_144))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_142_138 : Holds (checkFourth 152 146 142 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_142_141 : Holds (checkFourth 152 146 142 141 142 = false) := ⟨by decide +kernel⟩
theorem third_152_146_142 : RejectThird 152 146 142 :=
  third (join (fourth chunk_152_146_142_138.out) (fourth chunk_152_146_142_141.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_143_138 : Holds (checkFourth 152 146 143 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_143_141 : Holds (checkFourth 152 146 143 141 143 = false) := ⟨by decide +kernel⟩
theorem third_152_146_143 : RejectThird 152 146 143 :=
  third (join (fourth chunk_152_146_143_138.out) (fourth chunk_152_146_143_141.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_144_138 : Holds (checkFourth 152 146 144 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_144_141 : Holds (checkFourth 152 146 144 141 144 = false) := ⟨by decide +kernel⟩
theorem third_152_146_144 : RejectThird 152 146 144 :=
  third (join (fourth chunk_152_146_144_138.out) (fourth chunk_152_146_144_141.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_145_138 : Holds (checkFourth 152 146 145 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_145_141 : Holds (checkFourth 152 146 145 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_146_145_144 : Holds (checkFourth 152 146 145 144 145 = false) := ⟨by decide +kernel⟩
theorem third_152_146_145 : RejectThird 152 146 145 :=
  third (join (fourth chunk_152_146_145_138.out) (join (fourth chunk_152_146_145_141.out) (fourth chunk_152_146_145_144.out)))

theorem second_152_146 : RejectSecond 152 146 :=
  second (join (join (one third_152_146_142) (one third_152_146_143)) (join (one third_152_146_144) (one third_152_146_145)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_142_136 : Holds (checkFourth 152 147 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_142_139 : Holds (checkFourth 152 147 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_152_147_142 : RejectThird 152 147 142 :=
  third (join (fourth chunk_152_147_142_136.out) (fourth chunk_152_147_142_139.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_143_136 : Holds (checkFourth 152 147 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_143_139 : Holds (checkFourth 152 147 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_143_142 : Holds (checkFourth 152 147 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_152_147_143 : RejectThird 152 147 143 :=
  third (join (fourth chunk_152_147_143_136.out) (join (fourth chunk_152_147_143_139.out) (fourth chunk_152_147_143_142.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_144_136 : Holds (checkFourth 152 147 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_144_139 : Holds (checkFourth 152 147 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_144_142 : Holds (checkFourth 152 147 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_152_147_144 : RejectThird 152 147 144 :=
  third (join (fourth chunk_152_147_144_136.out) (join (fourth chunk_152_147_144_139.out) (fourth chunk_152_147_144_142.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_145_136 : Holds (checkFourth 152 147 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_145_139 : Holds (checkFourth 152 147 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_145_142 : Holds (checkFourth 152 147 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_152_147_145 : RejectThird 152 147 145 :=
  third (join (fourth chunk_152_147_145_136.out) (join (fourth chunk_152_147_145_139.out) (fourth chunk_152_147_145_142.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_146_136 : Holds (checkFourth 152 147 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_146_139 : Holds (checkFourth 152 147 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_146_142 : Holds (checkFourth 152 147 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_147_146_145 : Holds (checkFourth 152 147 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_152_147_146 : RejectThird 152 147 146 :=
  third (join (join (fourth chunk_152_147_146_136.out) (fourth chunk_152_147_146_139.out)) (join (fourth chunk_152_147_146_142.out) (fourth chunk_152_147_146_145.out)))

theorem second_152_147 : RejectSecond 152 147 :=
  second (join (join (one third_152_147_142) (one third_152_147_143)) (join (one third_152_147_144) (join (one third_152_147_145) (one third_152_147_146))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_142_134 : Holds (checkFourth 152 148 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_142_137 : Holds (checkFourth 152 148 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_142_140 : Holds (checkFourth 152 148 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_152_148_142 : RejectThird 152 148 142 :=
  third (join (fourth chunk_152_148_142_134.out) (join (fourth chunk_152_148_142_137.out) (fourth chunk_152_148_142_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_143_134 : Holds (checkFourth 152 148 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_143_137 : Holds (checkFourth 152 148 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_143_140 : Holds (checkFourth 152 148 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_152_148_143 : RejectThird 152 148 143 :=
  third (join (fourth chunk_152_148_143_134.out) (join (fourth chunk_152_148_143_137.out) (fourth chunk_152_148_143_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_144_134 : Holds (checkFourth 152 148 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_144_137 : Holds (checkFourth 152 148 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_144_140 : Holds (checkFourth 152 148 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_144_143 : Holds (checkFourth 152 148 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_152_148_144 : RejectThird 152 148 144 :=
  third (join (join (fourth chunk_152_148_144_134.out) (fourth chunk_152_148_144_137.out)) (join (fourth chunk_152_148_144_140.out) (fourth chunk_152_148_144_143.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_145_134 : Holds (checkFourth 152 148 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_145_137 : Holds (checkFourth 152 148 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_145_140 : Holds (checkFourth 152 148 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_145_143 : Holds (checkFourth 152 148 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_152_148_145 : RejectThird 152 148 145 :=
  third (join (join (fourth chunk_152_148_145_134.out) (fourth chunk_152_148_145_137.out)) (join (fourth chunk_152_148_145_140.out) (fourth chunk_152_148_145_143.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_146_134 : Holds (checkFourth 152 148 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_146_137 : Holds (checkFourth 152 148 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_146_140 : Holds (checkFourth 152 148 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_146_143 : Holds (checkFourth 152 148 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_152_148_146 : RejectThird 152 148 146 :=
  third (join (join (fourth chunk_152_148_146_134.out) (fourth chunk_152_148_146_137.out)) (join (fourth chunk_152_148_146_140.out) (fourth chunk_152_148_146_143.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_147_134 : Holds (checkFourth 152 148 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_147_137 : Holds (checkFourth 152 148 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_147_140 : Holds (checkFourth 152 148 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_147_143 : Holds (checkFourth 152 148 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_148_147_146 : Holds (checkFourth 152 148 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_152_148_147 : RejectThird 152 148 147 :=
  third (join (join (fourth chunk_152_148_147_134.out) (fourth chunk_152_148_147_137.out)) (join (fourth chunk_152_148_147_140.out) (join (fourth chunk_152_148_147_143.out) (fourth chunk_152_148_147_146.out))))

theorem second_152_148 : RejectSecond 152 148 :=
  second (join (join (one third_152_148_142) (join (one third_152_148_143) (one third_152_148_144))) (join (one third_152_148_145) (join (one third_152_148_146) (one third_152_148_147))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_142_130 : Holds (checkFourth 152 149 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_142_133 : Holds (checkFourth 152 149 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_142_136 : Holds (checkFourth 152 149 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_142_139 : Holds (checkFourth 152 149 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_152_149_142 : RejectThird 152 149 142 :=
  third (join (join (fourth chunk_152_149_142_130.out) (fourth chunk_152_149_142_133.out)) (join (fourth chunk_152_149_142_136.out) (fourth chunk_152_149_142_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_143_130 : Holds (checkFourth 152 149 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_143_133 : Holds (checkFourth 152 149 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_143_136 : Holds (checkFourth 152 149 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_143_139 : Holds (checkFourth 152 149 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_143_142 : Holds (checkFourth 152 149 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_152_149_143 : RejectThird 152 149 143 :=
  third (join (join (fourth chunk_152_149_143_130.out) (fourth chunk_152_149_143_133.out)) (join (fourth chunk_152_149_143_136.out) (join (fourth chunk_152_149_143_139.out) (fourth chunk_152_149_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_144_130 : Holds (checkFourth 152 149 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_144_133 : Holds (checkFourth 152 149 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_144_136 : Holds (checkFourth 152 149 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_144_139 : Holds (checkFourth 152 149 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_144_142 : Holds (checkFourth 152 149 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_152_149_144 : RejectThird 152 149 144 :=
  third (join (join (fourth chunk_152_149_144_130.out) (fourth chunk_152_149_144_133.out)) (join (fourth chunk_152_149_144_136.out) (join (fourth chunk_152_149_144_139.out) (fourth chunk_152_149_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_145_130 : Holds (checkFourth 152 149 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_145_133 : Holds (checkFourth 152 149 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_145_136 : Holds (checkFourth 152 149 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_145_139 : Holds (checkFourth 152 149 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_145_142 : Holds (checkFourth 152 149 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_152_149_145 : RejectThird 152 149 145 :=
  third (join (join (fourth chunk_152_149_145_130.out) (fourth chunk_152_149_145_133.out)) (join (fourth chunk_152_149_145_136.out) (join (fourth chunk_152_149_145_139.out) (fourth chunk_152_149_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_130 : Holds (checkFourth 152 149 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_133 : Holds (checkFourth 152 149 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_136 : Holds (checkFourth 152 149 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_139 : Holds (checkFourth 152 149 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_142 : Holds (checkFourth 152 149 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_146_145 : Holds (checkFourth 152 149 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_152_149_146 : RejectThird 152 149 146 :=
  third (join (join (fourth chunk_152_149_146_130.out) (join (fourth chunk_152_149_146_133.out) (fourth chunk_152_149_146_136.out))) (join (fourth chunk_152_149_146_139.out) (join (fourth chunk_152_149_146_142.out) (fourth chunk_152_149_146_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_130 : Holds (checkFourth 152 149 147 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_133 : Holds (checkFourth 152 149 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_136 : Holds (checkFourth 152 149 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_139 : Holds (checkFourth 152 149 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_142 : Holds (checkFourth 152 149 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_147_145 : Holds (checkFourth 152 149 147 145 147 = false) := ⟨by decide +kernel⟩
theorem third_152_149_147 : RejectThird 152 149 147 :=
  third (join (join (fourth chunk_152_149_147_130.out) (join (fourth chunk_152_149_147_133.out) (fourth chunk_152_149_147_136.out))) (join (fourth chunk_152_149_147_139.out) (join (fourth chunk_152_149_147_142.out) (fourth chunk_152_149_147_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_130 : Holds (checkFourth 152 149 148 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_133 : Holds (checkFourth 152 149 148 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_136 : Holds (checkFourth 152 149 148 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_139 : Holds (checkFourth 152 149 148 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_142 : Holds (checkFourth 152 149 148 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_149_148_145 : Holds (checkFourth 152 149 148 145 148 = false) := ⟨by decide +kernel⟩
theorem third_152_149_148 : RejectThird 152 149 148 :=
  third (join (join (fourth chunk_152_149_148_130.out) (join (fourth chunk_152_149_148_133.out) (fourth chunk_152_149_148_136.out))) (join (fourth chunk_152_149_148_139.out) (join (fourth chunk_152_149_148_142.out) (fourth chunk_152_149_148_145.out))))

theorem second_152_149 : RejectSecond 152 149 :=
  second (join (join (one third_152_149_142) (join (one third_152_149_143) (one third_152_149_144))) (join (join (one third_152_149_145) (one third_152_149_146)) (join (one third_152_149_147) (one third_152_149_148))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_141_128 : Holds (checkFourth 152 150 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_141_131 : Holds (checkFourth 152 150 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_141_134 : Holds (checkFourth 152 150 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_141_137 : Holds (checkFourth 152 150 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_141_140 : Holds (checkFourth 152 150 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_152_150_141 : RejectThird 152 150 141 :=
  third (join (join (fourth chunk_152_150_141_128.out) (fourth chunk_152_150_141_131.out)) (join (fourth chunk_152_150_141_134.out) (join (fourth chunk_152_150_141_137.out) (fourth chunk_152_150_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_142_128 : Holds (checkFourth 152 150 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_142_131 : Holds (checkFourth 152 150 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_142_134 : Holds (checkFourth 152 150 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_142_137 : Holds (checkFourth 152 150 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_142_140 : Holds (checkFourth 152 150 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_152_150_142 : RejectThird 152 150 142 :=
  third (join (join (fourth chunk_152_150_142_128.out) (fourth chunk_152_150_142_131.out)) (join (fourth chunk_152_150_142_134.out) (join (fourth chunk_152_150_142_137.out) (fourth chunk_152_150_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_143_128 : Holds (checkFourth 152 150 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_143_131 : Holds (checkFourth 152 150 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_143_134 : Holds (checkFourth 152 150 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_143_137 : Holds (checkFourth 152 150 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_143_140 : Holds (checkFourth 152 150 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_152_150_143 : RejectThird 152 150 143 :=
  third (join (join (fourth chunk_152_150_143_128.out) (fourth chunk_152_150_143_131.out)) (join (fourth chunk_152_150_143_134.out) (join (fourth chunk_152_150_143_137.out) (fourth chunk_152_150_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_128 : Holds (checkFourth 152 150 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_131 : Holds (checkFourth 152 150 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_134 : Holds (checkFourth 152 150 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_137 : Holds (checkFourth 152 150 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_140 : Holds (checkFourth 152 150 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_144_143 : Holds (checkFourth 152 150 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_152_150_144 : RejectThird 152 150 144 :=
  third (join (join (fourth chunk_152_150_144_128.out) (join (fourth chunk_152_150_144_131.out) (fourth chunk_152_150_144_134.out))) (join (fourth chunk_152_150_144_137.out) (join (fourth chunk_152_150_144_140.out) (fourth chunk_152_150_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_128 : Holds (checkFourth 152 150 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_131 : Holds (checkFourth 152 150 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_134 : Holds (checkFourth 152 150 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_137 : Holds (checkFourth 152 150 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_140 : Holds (checkFourth 152 150 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_145_143 : Holds (checkFourth 152 150 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_152_150_145 : RejectThird 152 150 145 :=
  third (join (join (fourth chunk_152_150_145_128.out) (join (fourth chunk_152_150_145_131.out) (fourth chunk_152_150_145_134.out))) (join (fourth chunk_152_150_145_137.out) (join (fourth chunk_152_150_145_140.out) (fourth chunk_152_150_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_128 : Holds (checkFourth 152 150 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_131 : Holds (checkFourth 152 150 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_134 : Holds (checkFourth 152 150 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_137 : Holds (checkFourth 152 150 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_140 : Holds (checkFourth 152 150 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_146_143 : Holds (checkFourth 152 150 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_152_150_146 : RejectThird 152 150 146 :=
  third (join (join (fourth chunk_152_150_146_128.out) (join (fourth chunk_152_150_146_131.out) (fourth chunk_152_150_146_134.out))) (join (fourth chunk_152_150_146_137.out) (join (fourth chunk_152_150_146_140.out) (fourth chunk_152_150_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_128 : Holds (checkFourth 152 150 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_131 : Holds (checkFourth 152 150 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_134 : Holds (checkFourth 152 150 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_137 : Holds (checkFourth 152 150 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_140 : Holds (checkFourth 152 150 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_143 : Holds (checkFourth 152 150 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_147_146 : Holds (checkFourth 152 150 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_152_150_147 : RejectThird 152 150 147 :=
  third (join (join (fourth chunk_152_150_147_128.out) (join (fourth chunk_152_150_147_131.out) (fourth chunk_152_150_147_134.out))) (join (join (fourth chunk_152_150_147_137.out) (fourth chunk_152_150_147_140.out)) (join (fourth chunk_152_150_147_143.out) (fourth chunk_152_150_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_128 : Holds (checkFourth 152 150 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_131 : Holds (checkFourth 152 150 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_134 : Holds (checkFourth 152 150 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_137 : Holds (checkFourth 152 150 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_140 : Holds (checkFourth 152 150 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_143 : Holds (checkFourth 152 150 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_148_146 : Holds (checkFourth 152 150 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_152_150_148 : RejectThird 152 150 148 :=
  third (join (join (fourth chunk_152_150_148_128.out) (join (fourth chunk_152_150_148_131.out) (fourth chunk_152_150_148_134.out))) (join (join (fourth chunk_152_150_148_137.out) (fourth chunk_152_150_148_140.out)) (join (fourth chunk_152_150_148_143.out) (fourth chunk_152_150_148_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_128 : Holds (checkFourth 152 150 149 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_131 : Holds (checkFourth 152 150 149 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_134 : Holds (checkFourth 152 150 149 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_137 : Holds (checkFourth 152 150 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_140 : Holds (checkFourth 152 150 149 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_143 : Holds (checkFourth 152 150 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_150_149_146 : Holds (checkFourth 152 150 149 146 149 = false) := ⟨by decide +kernel⟩
theorem third_152_150_149 : RejectThird 152 150 149 :=
  third (join (join (fourth chunk_152_150_149_128.out) (join (fourth chunk_152_150_149_131.out) (fourth chunk_152_150_149_134.out))) (join (join (fourth chunk_152_150_149_137.out) (fourth chunk_152_150_149_140.out)) (join (fourth chunk_152_150_149_143.out) (fourth chunk_152_150_149_146.out))))

theorem second_152_150 : RejectSecond 152 150 :=
  second (join (join (join (one third_152_150_141) (one third_152_150_142)) (join (one third_152_150_143) (one third_152_150_144))) (join (join (one third_152_150_145) (one third_152_150_146)) (join (one third_152_150_147) (join (one third_152_150_148) (one third_152_150_149)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_140_128 : Holds (checkFourth 152 151 140 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_140_131 : Holds (checkFourth 152 151 140 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_140_134 : Holds (checkFourth 152 151 140 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_140_137 : Holds (checkFourth 152 151 140 137 140 = false) := ⟨by decide +kernel⟩
theorem third_152_151_140 : RejectThird 152 151 140 :=
  third (join (join (fourth chunk_152_151_140_128.out) (fourth chunk_152_151_140_131.out)) (join (fourth chunk_152_151_140_134.out) (fourth chunk_152_151_140_137.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_141_128 : Holds (checkFourth 152 151 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_141_131 : Holds (checkFourth 152 151 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_141_134 : Holds (checkFourth 152 151 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_141_137 : Holds (checkFourth 152 151 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_141_140 : Holds (checkFourth 152 151 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_152_151_141 : RejectThird 152 151 141 :=
  third (join (join (fourth chunk_152_151_141_128.out) (fourth chunk_152_151_141_131.out)) (join (fourth chunk_152_151_141_134.out) (join (fourth chunk_152_151_141_137.out) (fourth chunk_152_151_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_142_128 : Holds (checkFourth 152 151 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_142_131 : Holds (checkFourth 152 151 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_142_134 : Holds (checkFourth 152 151 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_142_137 : Holds (checkFourth 152 151 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_142_140 : Holds (checkFourth 152 151 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_152_151_142 : RejectThird 152 151 142 :=
  third (join (join (fourth chunk_152_151_142_128.out) (fourth chunk_152_151_142_131.out)) (join (fourth chunk_152_151_142_134.out) (join (fourth chunk_152_151_142_137.out) (fourth chunk_152_151_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_143_128 : Holds (checkFourth 152 151 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_143_131 : Holds (checkFourth 152 151 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_143_134 : Holds (checkFourth 152 151 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_143_137 : Holds (checkFourth 152 151 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_143_140 : Holds (checkFourth 152 151 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_152_151_143 : RejectThird 152 151 143 :=
  third (join (join (fourth chunk_152_151_143_128.out) (fourth chunk_152_151_143_131.out)) (join (fourth chunk_152_151_143_134.out) (join (fourth chunk_152_151_143_137.out) (fourth chunk_152_151_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_128 : Holds (checkFourth 152 151 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_131 : Holds (checkFourth 152 151 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_134 : Holds (checkFourth 152 151 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_137 : Holds (checkFourth 152 151 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_140 : Holds (checkFourth 152 151 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_144_143 : Holds (checkFourth 152 151 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_152_151_144 : RejectThird 152 151 144 :=
  third (join (join (fourth chunk_152_151_144_128.out) (join (fourth chunk_152_151_144_131.out) (fourth chunk_152_151_144_134.out))) (join (fourth chunk_152_151_144_137.out) (join (fourth chunk_152_151_144_140.out) (fourth chunk_152_151_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_128 : Holds (checkFourth 152 151 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_131 : Holds (checkFourth 152 151 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_134 : Holds (checkFourth 152 151 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_137 : Holds (checkFourth 152 151 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_140 : Holds (checkFourth 152 151 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_145_143 : Holds (checkFourth 152 151 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_152_151_145 : RejectThird 152 151 145 :=
  third (join (join (fourth chunk_152_151_145_128.out) (join (fourth chunk_152_151_145_131.out) (fourth chunk_152_151_145_134.out))) (join (fourth chunk_152_151_145_137.out) (join (fourth chunk_152_151_145_140.out) (fourth chunk_152_151_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_128 : Holds (checkFourth 152 151 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_131 : Holds (checkFourth 152 151 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_134 : Holds (checkFourth 152 151 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_137 : Holds (checkFourth 152 151 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_140 : Holds (checkFourth 152 151 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_146_143 : Holds (checkFourth 152 151 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_152_151_146 : RejectThird 152 151 146 :=
  third (join (join (fourth chunk_152_151_146_128.out) (join (fourth chunk_152_151_146_131.out) (fourth chunk_152_151_146_134.out))) (join (fourth chunk_152_151_146_137.out) (join (fourth chunk_152_151_146_140.out) (fourth chunk_152_151_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_128 : Holds (checkFourth 152 151 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_131 : Holds (checkFourth 152 151 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_134 : Holds (checkFourth 152 151 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_137 : Holds (checkFourth 152 151 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_140 : Holds (checkFourth 152 151 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_143 : Holds (checkFourth 152 151 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_147_146 : Holds (checkFourth 152 151 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_152_151_147 : RejectThird 152 151 147 :=
  third (join (join (fourth chunk_152_151_147_128.out) (join (fourth chunk_152_151_147_131.out) (fourth chunk_152_151_147_134.out))) (join (join (fourth chunk_152_151_147_137.out) (fourth chunk_152_151_147_140.out)) (join (fourth chunk_152_151_147_143.out) (fourth chunk_152_151_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_128 : Holds (checkFourth 152 151 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_131 : Holds (checkFourth 152 151 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_134 : Holds (checkFourth 152 151 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_137 : Holds (checkFourth 152 151 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_140 : Holds (checkFourth 152 151 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_143 : Holds (checkFourth 152 151 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_148_146 : Holds (checkFourth 152 151 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_152_151_148 : RejectThird 152 151 148 :=
  third (join (join (fourth chunk_152_151_148_128.out) (join (fourth chunk_152_151_148_131.out) (fourth chunk_152_151_148_134.out))) (join (join (fourth chunk_152_151_148_137.out) (fourth chunk_152_151_148_140.out)) (join (fourth chunk_152_151_148_143.out) (fourth chunk_152_151_148_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_128 : Holds (checkFourth 152 151 149 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_131 : Holds (checkFourth 152 151 149 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_134 : Holds (checkFourth 152 151 149 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_137 : Holds (checkFourth 152 151 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_140 : Holds (checkFourth 152 151 149 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_143 : Holds (checkFourth 152 151 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_149_146 : Holds (checkFourth 152 151 149 146 149 = false) := ⟨by decide +kernel⟩
theorem third_152_151_149 : RejectThird 152 151 149 :=
  third (join (join (fourth chunk_152_151_149_128.out) (join (fourth chunk_152_151_149_131.out) (fourth chunk_152_151_149_134.out))) (join (join (fourth chunk_152_151_149_137.out) (fourth chunk_152_151_149_140.out)) (join (fourth chunk_152_151_149_143.out) (fourth chunk_152_151_149_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_128 : Holds (checkFourth 152 151 150 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_131 : Holds (checkFourth 152 151 150 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_134 : Holds (checkFourth 152 151 150 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_137 : Holds (checkFourth 152 151 150 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_140 : Holds (checkFourth 152 151 150 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_143 : Holds (checkFourth 152 151 150 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_146 : Holds (checkFourth 152 151 150 146 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_152_151_150_149 : Holds (checkFourth 152 151 150 149 150 = false) := ⟨by decide +kernel⟩
theorem third_152_151_150 : RejectThird 152 151 150 :=
  third (join (join (join (fourth chunk_152_151_150_128.out) (fourth chunk_152_151_150_131.out)) (join (fourth chunk_152_151_150_134.out) (fourth chunk_152_151_150_137.out))) (join (join (fourth chunk_152_151_150_140.out) (fourth chunk_152_151_150_143.out)) (join (fourth chunk_152_151_150_146.out) (fourth chunk_152_151_150_149.out))))

theorem second_152_151 : RejectSecond 152 151 :=
  second (join (join (join (one third_152_151_140) (one third_152_151_141)) (join (one third_152_151_142) (join (one third_152_151_143) (one third_152_151_144)))) (join (join (one third_152_151_145) (join (one third_152_151_146) (one third_152_151_147))) (join (one third_152_151_148) (join (one third_152_151_149) (one third_152_151_150)))))

theorem allSeconds152 : Between (RejectSecond 152) 143 152 :=
  (join (join (join (one second_152_143) (one second_152_144)) (join (one second_152_145) (one second_152_146))) (join (join (one second_152_147) (one second_152_148)) (join (one second_152_149) (join (one second_152_150) (one second_152_151)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_143_142_140 : Holds (checkFourth 153 143 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_153_143_142 : RejectThird 153 143 142 :=
  third (fourth chunk_153_143_142_140.out)

theorem second_153_143 : RejectSecond 153 143 :=
  second (one third_153_143_142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_144_141_138 : Holds (checkFourth 153 144 141 138 141 = false) := ⟨by decide +kernel⟩
theorem third_153_144_141 : RejectThird 153 144 141 :=
  third (fourth chunk_153_144_141_138.out)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_144_142_138 : Holds (checkFourth 153 144 142 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_144_142_141 : Holds (checkFourth 153 144 142 141 142 = false) := ⟨by decide +kernel⟩
theorem third_153_144_142 : RejectThird 153 144 142 :=
  third (join (fourth chunk_153_144_142_138.out) (fourth chunk_153_144_142_141.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_144_143_138 : Holds (checkFourth 153 144 143 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_144_143_141 : Holds (checkFourth 153 144 143 141 143 = false) := ⟨by decide +kernel⟩
theorem third_153_144_143 : RejectThird 153 144 143 :=
  third (join (fourth chunk_153_144_143_138.out) (fourth chunk_153_144_143_141.out))

theorem second_153_144 : RejectSecond 153 144 :=
  second (join (one third_153_144_141) (join (one third_153_144_142) (one third_153_144_143)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_141_137 : Holds (checkFourth 153 145 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_141_140 : Holds (checkFourth 153 145 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_153_145_141 : RejectThird 153 145 141 :=
  third (join (fourth chunk_153_145_141_137.out) (fourth chunk_153_145_141_140.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_142_137 : Holds (checkFourth 153 145 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_142_140 : Holds (checkFourth 153 145 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_153_145_142 : RejectThird 153 145 142 :=
  third (join (fourth chunk_153_145_142_137.out) (fourth chunk_153_145_142_140.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_143_137 : Holds (checkFourth 153 145 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_143_140 : Holds (checkFourth 153 145 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_153_145_143 : RejectThird 153 145 143 :=
  third (join (fourth chunk_153_145_143_137.out) (fourth chunk_153_145_143_140.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_144_137 : Holds (checkFourth 153 145 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_144_140 : Holds (checkFourth 153 145 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_145_144_143 : Holds (checkFourth 153 145 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_153_145_144 : RejectThird 153 145 144 :=
  third (join (fourth chunk_153_145_144_137.out) (join (fourth chunk_153_145_144_140.out) (fourth chunk_153_145_144_143.out)))

theorem second_153_145 : RejectSecond 153 145 :=
  second (join (join (one third_153_145_141) (one third_153_145_142)) (join (one third_153_145_143) (one third_153_145_144)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_141_136 : Holds (checkFourth 153 146 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_141_139 : Holds (checkFourth 153 146 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_153_146_141 : RejectThird 153 146 141 :=
  third (join (fourth chunk_153_146_141_136.out) (fourth chunk_153_146_141_139.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_142_136 : Holds (checkFourth 153 146 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_142_139 : Holds (checkFourth 153 146 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_153_146_142 : RejectThird 153 146 142 :=
  third (join (fourth chunk_153_146_142_136.out) (fourth chunk_153_146_142_139.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_143_136 : Holds (checkFourth 153 146 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_143_139 : Holds (checkFourth 153 146 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_143_142 : Holds (checkFourth 153 146 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_153_146_143 : RejectThird 153 146 143 :=
  third (join (fourth chunk_153_146_143_136.out) (join (fourth chunk_153_146_143_139.out) (fourth chunk_153_146_143_142.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_144_136 : Holds (checkFourth 153 146 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_144_139 : Holds (checkFourth 153 146 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_144_142 : Holds (checkFourth 153 146 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_153_146_144 : RejectThird 153 146 144 :=
  third (join (fourth chunk_153_146_144_136.out) (join (fourth chunk_153_146_144_139.out) (fourth chunk_153_146_144_142.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_145_136 : Holds (checkFourth 153 146 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_145_139 : Holds (checkFourth 153 146 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_146_145_142 : Holds (checkFourth 153 146 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_153_146_145 : RejectThird 153 146 145 :=
  third (join (fourth chunk_153_146_145_136.out) (join (fourth chunk_153_146_145_139.out) (fourth chunk_153_146_145_142.out)))

theorem second_153_146 : RejectSecond 153 146 :=
  second (join (join (one third_153_146_141) (one third_153_146_142)) (join (one third_153_146_143) (join (one third_153_146_144) (one third_153_146_145))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_141_134 : Holds (checkFourth 153 147 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_141_137 : Holds (checkFourth 153 147 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_141_140 : Holds (checkFourth 153 147 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_153_147_141 : RejectThird 153 147 141 :=
  third (join (fourth chunk_153_147_141_134.out) (join (fourth chunk_153_147_141_137.out) (fourth chunk_153_147_141_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_142_134 : Holds (checkFourth 153 147 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_142_137 : Holds (checkFourth 153 147 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_142_140 : Holds (checkFourth 153 147 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_153_147_142 : RejectThird 153 147 142 :=
  third (join (fourth chunk_153_147_142_134.out) (join (fourth chunk_153_147_142_137.out) (fourth chunk_153_147_142_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_143_134 : Holds (checkFourth 153 147 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_143_137 : Holds (checkFourth 153 147 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_143_140 : Holds (checkFourth 153 147 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_153_147_143 : RejectThird 153 147 143 :=
  third (join (fourth chunk_153_147_143_134.out) (join (fourth chunk_153_147_143_137.out) (fourth chunk_153_147_143_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_144_134 : Holds (checkFourth 153 147 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_144_137 : Holds (checkFourth 153 147 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_144_140 : Holds (checkFourth 153 147 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_144_143 : Holds (checkFourth 153 147 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_153_147_144 : RejectThird 153 147 144 :=
  third (join (join (fourth chunk_153_147_144_134.out) (fourth chunk_153_147_144_137.out)) (join (fourth chunk_153_147_144_140.out) (fourth chunk_153_147_144_143.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_145_134 : Holds (checkFourth 153 147 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_145_137 : Holds (checkFourth 153 147 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_145_140 : Holds (checkFourth 153 147 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_145_143 : Holds (checkFourth 153 147 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_153_147_145 : RejectThird 153 147 145 :=
  third (join (join (fourth chunk_153_147_145_134.out) (fourth chunk_153_147_145_137.out)) (join (fourth chunk_153_147_145_140.out) (fourth chunk_153_147_145_143.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_146_134 : Holds (checkFourth 153 147 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_146_137 : Holds (checkFourth 153 147 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_146_140 : Holds (checkFourth 153 147 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_147_146_143 : Holds (checkFourth 153 147 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_153_147_146 : RejectThird 153 147 146 :=
  third (join (join (fourth chunk_153_147_146_134.out) (fourth chunk_153_147_146_137.out)) (join (fourth chunk_153_147_146_140.out) (fourth chunk_153_147_146_143.out)))

theorem second_153_147 : RejectSecond 153 147 :=
  second (join (join (one third_153_147_141) (join (one third_153_147_142) (one third_153_147_143))) (join (one third_153_147_144) (join (one third_153_147_145) (one third_153_147_146))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_141_130 : Holds (checkFourth 153 148 141 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_141_133 : Holds (checkFourth 153 148 141 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_141_136 : Holds (checkFourth 153 148 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_141_139 : Holds (checkFourth 153 148 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_153_148_141 : RejectThird 153 148 141 :=
  third (join (join (fourth chunk_153_148_141_130.out) (fourth chunk_153_148_141_133.out)) (join (fourth chunk_153_148_141_136.out) (fourth chunk_153_148_141_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_142_130 : Holds (checkFourth 153 148 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_142_133 : Holds (checkFourth 153 148 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_142_136 : Holds (checkFourth 153 148 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_142_139 : Holds (checkFourth 153 148 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_153_148_142 : RejectThird 153 148 142 :=
  third (join (join (fourth chunk_153_148_142_130.out) (fourth chunk_153_148_142_133.out)) (join (fourth chunk_153_148_142_136.out) (fourth chunk_153_148_142_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_143_130 : Holds (checkFourth 153 148 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_143_133 : Holds (checkFourth 153 148 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_143_136 : Holds (checkFourth 153 148 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_143_139 : Holds (checkFourth 153 148 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_143_142 : Holds (checkFourth 153 148 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_153_148_143 : RejectThird 153 148 143 :=
  third (join (join (fourth chunk_153_148_143_130.out) (fourth chunk_153_148_143_133.out)) (join (fourth chunk_153_148_143_136.out) (join (fourth chunk_153_148_143_139.out) (fourth chunk_153_148_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_144_130 : Holds (checkFourth 153 148 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_144_133 : Holds (checkFourth 153 148 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_144_136 : Holds (checkFourth 153 148 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_144_139 : Holds (checkFourth 153 148 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_144_142 : Holds (checkFourth 153 148 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_153_148_144 : RejectThird 153 148 144 :=
  third (join (join (fourth chunk_153_148_144_130.out) (fourth chunk_153_148_144_133.out)) (join (fourth chunk_153_148_144_136.out) (join (fourth chunk_153_148_144_139.out) (fourth chunk_153_148_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_145_130 : Holds (checkFourth 153 148 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_145_133 : Holds (checkFourth 153 148 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_145_136 : Holds (checkFourth 153 148 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_145_139 : Holds (checkFourth 153 148 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_145_142 : Holds (checkFourth 153 148 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_153_148_145 : RejectThird 153 148 145 :=
  third (join (join (fourth chunk_153_148_145_130.out) (fourth chunk_153_148_145_133.out)) (join (fourth chunk_153_148_145_136.out) (join (fourth chunk_153_148_145_139.out) (fourth chunk_153_148_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_130 : Holds (checkFourth 153 148 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_133 : Holds (checkFourth 153 148 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_136 : Holds (checkFourth 153 148 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_139 : Holds (checkFourth 153 148 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_142 : Holds (checkFourth 153 148 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_146_145 : Holds (checkFourth 153 148 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_153_148_146 : RejectThird 153 148 146 :=
  third (join (join (fourth chunk_153_148_146_130.out) (join (fourth chunk_153_148_146_133.out) (fourth chunk_153_148_146_136.out))) (join (fourth chunk_153_148_146_139.out) (join (fourth chunk_153_148_146_142.out) (fourth chunk_153_148_146_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_130 : Holds (checkFourth 153 148 147 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_133 : Holds (checkFourth 153 148 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_136 : Holds (checkFourth 153 148 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_139 : Holds (checkFourth 153 148 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_142 : Holds (checkFourth 153 148 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_148_147_145 : Holds (checkFourth 153 148 147 145 147 = false) := ⟨by decide +kernel⟩
theorem third_153_148_147 : RejectThird 153 148 147 :=
  third (join (join (fourth chunk_153_148_147_130.out) (join (fourth chunk_153_148_147_133.out) (fourth chunk_153_148_147_136.out))) (join (fourth chunk_153_148_147_139.out) (join (fourth chunk_153_148_147_142.out) (fourth chunk_153_148_147_145.out))))

theorem second_153_148 : RejectSecond 153 148 :=
  second (join (join (one third_153_148_141) (join (one third_153_148_142) (one third_153_148_143))) (join (join (one third_153_148_144) (one third_153_148_145)) (join (one third_153_148_146) (one third_153_148_147))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_141_128 : Holds (checkFourth 153 149 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_141_131 : Holds (checkFourth 153 149 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_141_134 : Holds (checkFourth 153 149 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_141_137 : Holds (checkFourth 153 149 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_141_140 : Holds (checkFourth 153 149 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_153_149_141 : RejectThird 153 149 141 :=
  third (join (join (fourth chunk_153_149_141_128.out) (fourth chunk_153_149_141_131.out)) (join (fourth chunk_153_149_141_134.out) (join (fourth chunk_153_149_141_137.out) (fourth chunk_153_149_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_142_128 : Holds (checkFourth 153 149 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_142_131 : Holds (checkFourth 153 149 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_142_134 : Holds (checkFourth 153 149 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_142_137 : Holds (checkFourth 153 149 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_142_140 : Holds (checkFourth 153 149 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_153_149_142 : RejectThird 153 149 142 :=
  third (join (join (fourth chunk_153_149_142_128.out) (fourth chunk_153_149_142_131.out)) (join (fourth chunk_153_149_142_134.out) (join (fourth chunk_153_149_142_137.out) (fourth chunk_153_149_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_143_128 : Holds (checkFourth 153 149 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_143_131 : Holds (checkFourth 153 149 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_143_134 : Holds (checkFourth 153 149 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_143_137 : Holds (checkFourth 153 149 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_143_140 : Holds (checkFourth 153 149 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_153_149_143 : RejectThird 153 149 143 :=
  third (join (join (fourth chunk_153_149_143_128.out) (fourth chunk_153_149_143_131.out)) (join (fourth chunk_153_149_143_134.out) (join (fourth chunk_153_149_143_137.out) (fourth chunk_153_149_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_128 : Holds (checkFourth 153 149 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_131 : Holds (checkFourth 153 149 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_134 : Holds (checkFourth 153 149 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_137 : Holds (checkFourth 153 149 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_140 : Holds (checkFourth 153 149 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_144_143 : Holds (checkFourth 153 149 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_153_149_144 : RejectThird 153 149 144 :=
  third (join (join (fourth chunk_153_149_144_128.out) (join (fourth chunk_153_149_144_131.out) (fourth chunk_153_149_144_134.out))) (join (fourth chunk_153_149_144_137.out) (join (fourth chunk_153_149_144_140.out) (fourth chunk_153_149_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_128 : Holds (checkFourth 153 149 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_131 : Holds (checkFourth 153 149 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_134 : Holds (checkFourth 153 149 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_137 : Holds (checkFourth 153 149 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_140 : Holds (checkFourth 153 149 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_145_143 : Holds (checkFourth 153 149 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_153_149_145 : RejectThird 153 149 145 :=
  third (join (join (fourth chunk_153_149_145_128.out) (join (fourth chunk_153_149_145_131.out) (fourth chunk_153_149_145_134.out))) (join (fourth chunk_153_149_145_137.out) (join (fourth chunk_153_149_145_140.out) (fourth chunk_153_149_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_128 : Holds (checkFourth 153 149 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_131 : Holds (checkFourth 153 149 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_134 : Holds (checkFourth 153 149 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_137 : Holds (checkFourth 153 149 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_140 : Holds (checkFourth 153 149 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_146_143 : Holds (checkFourth 153 149 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_153_149_146 : RejectThird 153 149 146 :=
  third (join (join (fourth chunk_153_149_146_128.out) (join (fourth chunk_153_149_146_131.out) (fourth chunk_153_149_146_134.out))) (join (fourth chunk_153_149_146_137.out) (join (fourth chunk_153_149_146_140.out) (fourth chunk_153_149_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_128 : Holds (checkFourth 153 149 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_131 : Holds (checkFourth 153 149 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_134 : Holds (checkFourth 153 149 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_137 : Holds (checkFourth 153 149 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_140 : Holds (checkFourth 153 149 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_143 : Holds (checkFourth 153 149 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_147_146 : Holds (checkFourth 153 149 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_153_149_147 : RejectThird 153 149 147 :=
  third (join (join (fourth chunk_153_149_147_128.out) (join (fourth chunk_153_149_147_131.out) (fourth chunk_153_149_147_134.out))) (join (join (fourth chunk_153_149_147_137.out) (fourth chunk_153_149_147_140.out)) (join (fourth chunk_153_149_147_143.out) (fourth chunk_153_149_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_128 : Holds (checkFourth 153 149 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_131 : Holds (checkFourth 153 149 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_134 : Holds (checkFourth 153 149 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_137 : Holds (checkFourth 153 149 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_140 : Holds (checkFourth 153 149 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_143 : Holds (checkFourth 153 149 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_149_148_146 : Holds (checkFourth 153 149 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_153_149_148 : RejectThird 153 149 148 :=
  third (join (join (fourth chunk_153_149_148_128.out) (join (fourth chunk_153_149_148_131.out) (fourth chunk_153_149_148_134.out))) (join (join (fourth chunk_153_149_148_137.out) (fourth chunk_153_149_148_140.out)) (join (fourth chunk_153_149_148_143.out) (fourth chunk_153_149_148_146.out))))

theorem second_153_149 : RejectSecond 153 149 :=
  second (join (join (join (one third_153_149_141) (one third_153_149_142)) (join (one third_153_149_143) (one third_153_149_144))) (join (join (one third_153_149_145) (one third_153_149_146)) (join (one third_153_149_147) (one third_153_149_148))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_140_128 : Holds (checkFourth 153 150 140 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_140_131 : Holds (checkFourth 153 150 140 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_140_134 : Holds (checkFourth 153 150 140 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_140_137 : Holds (checkFourth 153 150 140 137 140 = false) := ⟨by decide +kernel⟩
theorem third_153_150_140 : RejectThird 153 150 140 :=
  third (join (join (fourth chunk_153_150_140_128.out) (fourth chunk_153_150_140_131.out)) (join (fourth chunk_153_150_140_134.out) (fourth chunk_153_150_140_137.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_141_128 : Holds (checkFourth 153 150 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_141_131 : Holds (checkFourth 153 150 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_141_134 : Holds (checkFourth 153 150 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_141_137 : Holds (checkFourth 153 150 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_141_140 : Holds (checkFourth 153 150 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_153_150_141 : RejectThird 153 150 141 :=
  third (join (join (fourth chunk_153_150_141_128.out) (fourth chunk_153_150_141_131.out)) (join (fourth chunk_153_150_141_134.out) (join (fourth chunk_153_150_141_137.out) (fourth chunk_153_150_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_142_128 : Holds (checkFourth 153 150 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_142_131 : Holds (checkFourth 153 150 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_142_134 : Holds (checkFourth 153 150 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_142_137 : Holds (checkFourth 153 150 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_142_140 : Holds (checkFourth 153 150 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_153_150_142 : RejectThird 153 150 142 :=
  third (join (join (fourth chunk_153_150_142_128.out) (fourth chunk_153_150_142_131.out)) (join (fourth chunk_153_150_142_134.out) (join (fourth chunk_153_150_142_137.out) (fourth chunk_153_150_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_143_128 : Holds (checkFourth 153 150 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_143_131 : Holds (checkFourth 153 150 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_143_134 : Holds (checkFourth 153 150 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_143_137 : Holds (checkFourth 153 150 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_143_140 : Holds (checkFourth 153 150 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_153_150_143 : RejectThird 153 150 143 :=
  third (join (join (fourth chunk_153_150_143_128.out) (fourth chunk_153_150_143_131.out)) (join (fourth chunk_153_150_143_134.out) (join (fourth chunk_153_150_143_137.out) (fourth chunk_153_150_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_128 : Holds (checkFourth 153 150 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_131 : Holds (checkFourth 153 150 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_134 : Holds (checkFourth 153 150 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_137 : Holds (checkFourth 153 150 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_140 : Holds (checkFourth 153 150 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_144_143 : Holds (checkFourth 153 150 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_153_150_144 : RejectThird 153 150 144 :=
  third (join (join (fourth chunk_153_150_144_128.out) (join (fourth chunk_153_150_144_131.out) (fourth chunk_153_150_144_134.out))) (join (fourth chunk_153_150_144_137.out) (join (fourth chunk_153_150_144_140.out) (fourth chunk_153_150_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_128 : Holds (checkFourth 153 150 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_131 : Holds (checkFourth 153 150 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_134 : Holds (checkFourth 153 150 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_137 : Holds (checkFourth 153 150 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_140 : Holds (checkFourth 153 150 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_145_143 : Holds (checkFourth 153 150 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_153_150_145 : RejectThird 153 150 145 :=
  third (join (join (fourth chunk_153_150_145_128.out) (join (fourth chunk_153_150_145_131.out) (fourth chunk_153_150_145_134.out))) (join (fourth chunk_153_150_145_137.out) (join (fourth chunk_153_150_145_140.out) (fourth chunk_153_150_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_128 : Holds (checkFourth 153 150 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_131 : Holds (checkFourth 153 150 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_134 : Holds (checkFourth 153 150 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_137 : Holds (checkFourth 153 150 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_140 : Holds (checkFourth 153 150 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_146_143 : Holds (checkFourth 153 150 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_153_150_146 : RejectThird 153 150 146 :=
  third (join (join (fourth chunk_153_150_146_128.out) (join (fourth chunk_153_150_146_131.out) (fourth chunk_153_150_146_134.out))) (join (fourth chunk_153_150_146_137.out) (join (fourth chunk_153_150_146_140.out) (fourth chunk_153_150_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_128 : Holds (checkFourth 153 150 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_131 : Holds (checkFourth 153 150 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_134 : Holds (checkFourth 153 150 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_137 : Holds (checkFourth 153 150 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_140 : Holds (checkFourth 153 150 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_143 : Holds (checkFourth 153 150 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_147_146 : Holds (checkFourth 153 150 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_153_150_147 : RejectThird 153 150 147 :=
  third (join (join (fourth chunk_153_150_147_128.out) (join (fourth chunk_153_150_147_131.out) (fourth chunk_153_150_147_134.out))) (join (join (fourth chunk_153_150_147_137.out) (fourth chunk_153_150_147_140.out)) (join (fourth chunk_153_150_147_143.out) (fourth chunk_153_150_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_128 : Holds (checkFourth 153 150 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_131 : Holds (checkFourth 153 150 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_134 : Holds (checkFourth 153 150 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_137 : Holds (checkFourth 153 150 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_140 : Holds (checkFourth 153 150 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_143 : Holds (checkFourth 153 150 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_148_146 : Holds (checkFourth 153 150 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_153_150_148 : RejectThird 153 150 148 :=
  third (join (join (fourth chunk_153_150_148_128.out) (join (fourth chunk_153_150_148_131.out) (fourth chunk_153_150_148_134.out))) (join (join (fourth chunk_153_150_148_137.out) (fourth chunk_153_150_148_140.out)) (join (fourth chunk_153_150_148_143.out) (fourth chunk_153_150_148_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_128 : Holds (checkFourth 153 150 149 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_131 : Holds (checkFourth 153 150 149 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_134 : Holds (checkFourth 153 150 149 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_137 : Holds (checkFourth 153 150 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_140 : Holds (checkFourth 153 150 149 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_143 : Holds (checkFourth 153 150 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_150_149_146 : Holds (checkFourth 153 150 149 146 149 = false) := ⟨by decide +kernel⟩
theorem third_153_150_149 : RejectThird 153 150 149 :=
  third (join (join (fourth chunk_153_150_149_128.out) (join (fourth chunk_153_150_149_131.out) (fourth chunk_153_150_149_134.out))) (join (join (fourth chunk_153_150_149_137.out) (fourth chunk_153_150_149_140.out)) (join (fourth chunk_153_150_149_143.out) (fourth chunk_153_150_149_146.out))))

theorem second_153_150 : RejectSecond 153 150 :=
  second (join (join (join (one third_153_150_140) (one third_153_150_141)) (join (one third_153_150_142) (join (one third_153_150_143) (one third_153_150_144)))) (join (join (one third_153_150_145) (one third_153_150_146)) (join (one third_153_150_147) (join (one third_153_150_148) (one third_153_150_149)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_139_127 : Holds (checkFourth 153 151 139 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_139_130 : Holds (checkFourth 153 151 139 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_139_133 : Holds (checkFourth 153 151 139 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_139_136 : Holds (checkFourth 153 151 139 136 139 = false) := ⟨by decide +kernel⟩
theorem third_153_151_139 : RejectThird 153 151 139 :=
  third (join (join (fourth chunk_153_151_139_127.out) (fourth chunk_153_151_139_130.out)) (join (fourth chunk_153_151_139_133.out) (fourth chunk_153_151_139_136.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_140_127 : Holds (checkFourth 153 151 140 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_140_130 : Holds (checkFourth 153 151 140 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_140_133 : Holds (checkFourth 153 151 140 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_140_136 : Holds (checkFourth 153 151 140 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_140_139 : Holds (checkFourth 153 151 140 139 140 = false) := ⟨by decide +kernel⟩
theorem third_153_151_140 : RejectThird 153 151 140 :=
  third (join (join (fourth chunk_153_151_140_127.out) (fourth chunk_153_151_140_130.out)) (join (fourth chunk_153_151_140_133.out) (join (fourth chunk_153_151_140_136.out) (fourth chunk_153_151_140_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_141_127 : Holds (checkFourth 153 151 141 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_141_130 : Holds (checkFourth 153 151 141 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_141_133 : Holds (checkFourth 153 151 141 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_141_136 : Holds (checkFourth 153 151 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_141_139 : Holds (checkFourth 153 151 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_153_151_141 : RejectThird 153 151 141 :=
  third (join (join (fourth chunk_153_151_141_127.out) (fourth chunk_153_151_141_130.out)) (join (fourth chunk_153_151_141_133.out) (join (fourth chunk_153_151_141_136.out) (fourth chunk_153_151_141_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_142_127 : Holds (checkFourth 153 151 142 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_142_130 : Holds (checkFourth 153 151 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_142_133 : Holds (checkFourth 153 151 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_142_136 : Holds (checkFourth 153 151 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_142_139 : Holds (checkFourth 153 151 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_153_151_142 : RejectThird 153 151 142 :=
  third (join (join (fourth chunk_153_151_142_127.out) (fourth chunk_153_151_142_130.out)) (join (fourth chunk_153_151_142_133.out) (join (fourth chunk_153_151_142_136.out) (fourth chunk_153_151_142_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_127 : Holds (checkFourth 153 151 143 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_130 : Holds (checkFourth 153 151 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_133 : Holds (checkFourth 153 151 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_136 : Holds (checkFourth 153 151 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_139 : Holds (checkFourth 153 151 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_143_142 : Holds (checkFourth 153 151 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_153_151_143 : RejectThird 153 151 143 :=
  third (join (join (fourth chunk_153_151_143_127.out) (join (fourth chunk_153_151_143_130.out) (fourth chunk_153_151_143_133.out))) (join (fourth chunk_153_151_143_136.out) (join (fourth chunk_153_151_143_139.out) (fourth chunk_153_151_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_127 : Holds (checkFourth 153 151 144 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_130 : Holds (checkFourth 153 151 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_133 : Holds (checkFourth 153 151 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_136 : Holds (checkFourth 153 151 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_139 : Holds (checkFourth 153 151 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_144_142 : Holds (checkFourth 153 151 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_153_151_144 : RejectThird 153 151 144 :=
  third (join (join (fourth chunk_153_151_144_127.out) (join (fourth chunk_153_151_144_130.out) (fourth chunk_153_151_144_133.out))) (join (fourth chunk_153_151_144_136.out) (join (fourth chunk_153_151_144_139.out) (fourth chunk_153_151_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_127 : Holds (checkFourth 153 151 145 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_130 : Holds (checkFourth 153 151 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_133 : Holds (checkFourth 153 151 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_136 : Holds (checkFourth 153 151 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_139 : Holds (checkFourth 153 151 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_145_142 : Holds (checkFourth 153 151 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_153_151_145 : RejectThird 153 151 145 :=
  third (join (join (fourth chunk_153_151_145_127.out) (join (fourth chunk_153_151_145_130.out) (fourth chunk_153_151_145_133.out))) (join (fourth chunk_153_151_145_136.out) (join (fourth chunk_153_151_145_139.out) (fourth chunk_153_151_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_127 : Holds (checkFourth 153 151 146 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_130 : Holds (checkFourth 153 151 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_133 : Holds (checkFourth 153 151 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_136 : Holds (checkFourth 153 151 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_139 : Holds (checkFourth 153 151 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_142 : Holds (checkFourth 153 151 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_146_145 : Holds (checkFourth 153 151 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_153_151_146 : RejectThird 153 151 146 :=
  third (join (join (fourth chunk_153_151_146_127.out) (join (fourth chunk_153_151_146_130.out) (fourth chunk_153_151_146_133.out))) (join (join (fourth chunk_153_151_146_136.out) (fourth chunk_153_151_146_139.out)) (join (fourth chunk_153_151_146_142.out) (fourth chunk_153_151_146_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_127 : Holds (checkFourth 153 151 147 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_130 : Holds (checkFourth 153 151 147 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_133 : Holds (checkFourth 153 151 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_136 : Holds (checkFourth 153 151 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_139 : Holds (checkFourth 153 151 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_142 : Holds (checkFourth 153 151 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_147_145 : Holds (checkFourth 153 151 147 145 147 = false) := ⟨by decide +kernel⟩
theorem third_153_151_147 : RejectThird 153 151 147 :=
  third (join (join (fourth chunk_153_151_147_127.out) (join (fourth chunk_153_151_147_130.out) (fourth chunk_153_151_147_133.out))) (join (join (fourth chunk_153_151_147_136.out) (fourth chunk_153_151_147_139.out)) (join (fourth chunk_153_151_147_142.out) (fourth chunk_153_151_147_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_127 : Holds (checkFourth 153 151 148 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_130 : Holds (checkFourth 153 151 148 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_133 : Holds (checkFourth 153 151 148 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_136 : Holds (checkFourth 153 151 148 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_139 : Holds (checkFourth 153 151 148 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_142 : Holds (checkFourth 153 151 148 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_148_145 : Holds (checkFourth 153 151 148 145 148 = false) := ⟨by decide +kernel⟩
theorem third_153_151_148 : RejectThird 153 151 148 :=
  third (join (join (fourth chunk_153_151_148_127.out) (join (fourth chunk_153_151_148_130.out) (fourth chunk_153_151_148_133.out))) (join (join (fourth chunk_153_151_148_136.out) (fourth chunk_153_151_148_139.out)) (join (fourth chunk_153_151_148_142.out) (fourth chunk_153_151_148_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_127 : Holds (checkFourth 153 151 149 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_130 : Holds (checkFourth 153 151 149 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_133 : Holds (checkFourth 153 151 149 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_136 : Holds (checkFourth 153 151 149 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_139 : Holds (checkFourth 153 151 149 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_142 : Holds (checkFourth 153 151 149 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_145 : Holds (checkFourth 153 151 149 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_149_148 : Holds (checkFourth 153 151 149 148 149 = false) := ⟨by decide +kernel⟩
theorem third_153_151_149 : RejectThird 153 151 149 :=
  third (join (join (join (fourth chunk_153_151_149_127.out) (fourth chunk_153_151_149_130.out)) (join (fourth chunk_153_151_149_133.out) (fourth chunk_153_151_149_136.out))) (join (join (fourth chunk_153_151_149_139.out) (fourth chunk_153_151_149_142.out)) (join (fourth chunk_153_151_149_145.out) (fourth chunk_153_151_149_148.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_127 : Holds (checkFourth 153 151 150 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_130 : Holds (checkFourth 153 151 150 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_133 : Holds (checkFourth 153 151 150 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_136 : Holds (checkFourth 153 151 150 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_139 : Holds (checkFourth 153 151 150 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_142 : Holds (checkFourth 153 151 150 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_145 : Holds (checkFourth 153 151 150 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_151_150_148 : Holds (checkFourth 153 151 150 148 150 = false) := ⟨by decide +kernel⟩
theorem third_153_151_150 : RejectThird 153 151 150 :=
  third (join (join (join (fourth chunk_153_151_150_127.out) (fourth chunk_153_151_150_130.out)) (join (fourth chunk_153_151_150_133.out) (fourth chunk_153_151_150_136.out))) (join (join (fourth chunk_153_151_150_139.out) (fourth chunk_153_151_150_142.out)) (join (fourth chunk_153_151_150_145.out) (fourth chunk_153_151_150_148.out))))

theorem second_153_151 : RejectSecond 153 151 :=
  second (join (join (join (one third_153_151_139) (join (one third_153_151_140) (one third_153_151_141))) (join (one third_153_151_142) (join (one third_153_151_143) (one third_153_151_144)))) (join (join (one third_153_151_145) (join (one third_153_151_146) (one third_153_151_147))) (join (one third_153_151_148) (join (one third_153_151_149) (one third_153_151_150)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_139_127 : Holds (checkFourth 153 152 139 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_139_130 : Holds (checkFourth 153 152 139 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_139_133 : Holds (checkFourth 153 152 139 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_139_136 : Holds (checkFourth 153 152 139 136 139 = false) := ⟨by decide +kernel⟩
theorem third_153_152_139 : RejectThird 153 152 139 :=
  third (join (join (fourth chunk_153_152_139_127.out) (fourth chunk_153_152_139_130.out)) (join (fourth chunk_153_152_139_133.out) (fourth chunk_153_152_139_136.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_140_127 : Holds (checkFourth 153 152 140 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_140_130 : Holds (checkFourth 153 152 140 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_140_133 : Holds (checkFourth 153 152 140 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_140_136 : Holds (checkFourth 153 152 140 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_140_139 : Holds (checkFourth 153 152 140 139 140 = false) := ⟨by decide +kernel⟩
theorem third_153_152_140 : RejectThird 153 152 140 :=
  third (join (join (fourth chunk_153_152_140_127.out) (fourth chunk_153_152_140_130.out)) (join (fourth chunk_153_152_140_133.out) (join (fourth chunk_153_152_140_136.out) (fourth chunk_153_152_140_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_141_127 : Holds (checkFourth 153 152 141 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_141_130 : Holds (checkFourth 153 152 141 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_141_133 : Holds (checkFourth 153 152 141 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_141_136 : Holds (checkFourth 153 152 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_141_139 : Holds (checkFourth 153 152 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_153_152_141 : RejectThird 153 152 141 :=
  third (join (join (fourth chunk_153_152_141_127.out) (fourth chunk_153_152_141_130.out)) (join (fourth chunk_153_152_141_133.out) (join (fourth chunk_153_152_141_136.out) (fourth chunk_153_152_141_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_142_127 : Holds (checkFourth 153 152 142 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_142_130 : Holds (checkFourth 153 152 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_142_133 : Holds (checkFourth 153 152 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_142_136 : Holds (checkFourth 153 152 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_142_139 : Holds (checkFourth 153 152 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_153_152_142 : RejectThird 153 152 142 :=
  third (join (join (fourth chunk_153_152_142_127.out) (fourth chunk_153_152_142_130.out)) (join (fourth chunk_153_152_142_133.out) (join (fourth chunk_153_152_142_136.out) (fourth chunk_153_152_142_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_127 : Holds (checkFourth 153 152 143 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_130 : Holds (checkFourth 153 152 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_133 : Holds (checkFourth 153 152 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_136 : Holds (checkFourth 153 152 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_139 : Holds (checkFourth 153 152 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_143_142 : Holds (checkFourth 153 152 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_153_152_143 : RejectThird 153 152 143 :=
  third (join (join (fourth chunk_153_152_143_127.out) (join (fourth chunk_153_152_143_130.out) (fourth chunk_153_152_143_133.out))) (join (fourth chunk_153_152_143_136.out) (join (fourth chunk_153_152_143_139.out) (fourth chunk_153_152_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_127 : Holds (checkFourth 153 152 144 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_130 : Holds (checkFourth 153 152 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_133 : Holds (checkFourth 153 152 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_136 : Holds (checkFourth 153 152 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_139 : Holds (checkFourth 153 152 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_144_142 : Holds (checkFourth 153 152 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_153_152_144 : RejectThird 153 152 144 :=
  third (join (join (fourth chunk_153_152_144_127.out) (join (fourth chunk_153_152_144_130.out) (fourth chunk_153_152_144_133.out))) (join (fourth chunk_153_152_144_136.out) (join (fourth chunk_153_152_144_139.out) (fourth chunk_153_152_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_127 : Holds (checkFourth 153 152 145 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_130 : Holds (checkFourth 153 152 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_133 : Holds (checkFourth 153 152 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_136 : Holds (checkFourth 153 152 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_139 : Holds (checkFourth 153 152 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_145_142 : Holds (checkFourth 153 152 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_153_152_145 : RejectThird 153 152 145 :=
  third (join (join (fourth chunk_153_152_145_127.out) (join (fourth chunk_153_152_145_130.out) (fourth chunk_153_152_145_133.out))) (join (fourth chunk_153_152_145_136.out) (join (fourth chunk_153_152_145_139.out) (fourth chunk_153_152_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_127 : Holds (checkFourth 153 152 146 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_130 : Holds (checkFourth 153 152 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_133 : Holds (checkFourth 153 152 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_136 : Holds (checkFourth 153 152 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_139 : Holds (checkFourth 153 152 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_142 : Holds (checkFourth 153 152 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_146_145 : Holds (checkFourth 153 152 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_153_152_146 : RejectThird 153 152 146 :=
  third (join (join (fourth chunk_153_152_146_127.out) (join (fourth chunk_153_152_146_130.out) (fourth chunk_153_152_146_133.out))) (join (join (fourth chunk_153_152_146_136.out) (fourth chunk_153_152_146_139.out)) (join (fourth chunk_153_152_146_142.out) (fourth chunk_153_152_146_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_127 : Holds (checkFourth 153 152 147 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_130 : Holds (checkFourth 153 152 147 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_133 : Holds (checkFourth 153 152 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_136 : Holds (checkFourth 153 152 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_139 : Holds (checkFourth 153 152 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_142 : Holds (checkFourth 153 152 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_147_145 : Holds (checkFourth 153 152 147 145 147 = false) := ⟨by decide +kernel⟩
theorem third_153_152_147 : RejectThird 153 152 147 :=
  third (join (join (fourth chunk_153_152_147_127.out) (join (fourth chunk_153_152_147_130.out) (fourth chunk_153_152_147_133.out))) (join (join (fourth chunk_153_152_147_136.out) (fourth chunk_153_152_147_139.out)) (join (fourth chunk_153_152_147_142.out) (fourth chunk_153_152_147_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_127 : Holds (checkFourth 153 152 148 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_130 : Holds (checkFourth 153 152 148 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_133 : Holds (checkFourth 153 152 148 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_136 : Holds (checkFourth 153 152 148 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_139 : Holds (checkFourth 153 152 148 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_142 : Holds (checkFourth 153 152 148 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_148_145 : Holds (checkFourth 153 152 148 145 148 = false) := ⟨by decide +kernel⟩
theorem third_153_152_148 : RejectThird 153 152 148 :=
  third (join (join (fourth chunk_153_152_148_127.out) (join (fourth chunk_153_152_148_130.out) (fourth chunk_153_152_148_133.out))) (join (join (fourth chunk_153_152_148_136.out) (fourth chunk_153_152_148_139.out)) (join (fourth chunk_153_152_148_142.out) (fourth chunk_153_152_148_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_127 : Holds (checkFourth 153 152 149 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_130 : Holds (checkFourth 153 152 149 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_133 : Holds (checkFourth 153 152 149 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_136 : Holds (checkFourth 153 152 149 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_139 : Holds (checkFourth 153 152 149 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_142 : Holds (checkFourth 153 152 149 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_145 : Holds (checkFourth 153 152 149 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_149_148 : Holds (checkFourth 153 152 149 148 149 = false) := ⟨by decide +kernel⟩
theorem third_153_152_149 : RejectThird 153 152 149 :=
  third (join (join (join (fourth chunk_153_152_149_127.out) (fourth chunk_153_152_149_130.out)) (join (fourth chunk_153_152_149_133.out) (fourth chunk_153_152_149_136.out))) (join (join (fourth chunk_153_152_149_139.out) (fourth chunk_153_152_149_142.out)) (join (fourth chunk_153_152_149_145.out) (fourth chunk_153_152_149_148.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_127 : Holds (checkFourth 153 152 150 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_130 : Holds (checkFourth 153 152 150 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_133 : Holds (checkFourth 153 152 150 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_136 : Holds (checkFourth 153 152 150 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_139 : Holds (checkFourth 153 152 150 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_142 : Holds (checkFourth 153 152 150 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_145 : Holds (checkFourth 153 152 150 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_150_148 : Holds (checkFourth 153 152 150 148 150 = false) := ⟨by decide +kernel⟩
theorem third_153_152_150 : RejectThird 153 152 150 :=
  third (join (join (join (fourth chunk_153_152_150_127.out) (fourth chunk_153_152_150_130.out)) (join (fourth chunk_153_152_150_133.out) (fourth chunk_153_152_150_136.out))) (join (join (fourth chunk_153_152_150_139.out) (fourth chunk_153_152_150_142.out)) (join (fourth chunk_153_152_150_145.out) (fourth chunk_153_152_150_148.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_127 : Holds (checkFourth 153 152 151 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_130 : Holds (checkFourth 153 152 151 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_133 : Holds (checkFourth 153 152 151 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_136 : Holds (checkFourth 153 152 151 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_139 : Holds (checkFourth 153 152 151 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_142 : Holds (checkFourth 153 152 151 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_145 : Holds (checkFourth 153 152 151 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def chunk_153_152_151_148 : Holds (checkFourth 153 152 151 148 151 = false) := ⟨by decide +kernel⟩
theorem third_153_152_151 : RejectThird 153 152 151 :=
  third (join (join (join (fourth chunk_153_152_151_127.out) (fourth chunk_153_152_151_130.out)) (join (fourth chunk_153_152_151_133.out) (fourth chunk_153_152_151_136.out))) (join (join (fourth chunk_153_152_151_139.out) (fourth chunk_153_152_151_142.out)) (join (fourth chunk_153_152_151_145.out) (fourth chunk_153_152_151_148.out))))

theorem second_153_152 : RejectSecond 153 152 :=
  second (join (join (join (one third_153_152_139) (join (one third_153_152_140) (one third_153_152_141))) (join (one third_153_152_142) (join (one third_153_152_143) (one third_153_152_144)))) (join (join (one third_153_152_145) (join (one third_153_152_146) (one third_153_152_147))) (join (join (one third_153_152_148) (one third_153_152_149)) (join (one third_153_152_150) (one third_153_152_151)))))

theorem allSeconds153 : Between (RejectSecond 153) 143 153 :=
  (join (join (join (one second_153_143) (one second_153_144)) (join (one second_153_145) (join (one second_153_146) (one second_153_147)))) (join (join (one second_153_148) (one second_153_149)) (join (one second_153_150) (join (one second_153_151) (one second_153_152)))))

theorem collide {N b : ℕ} (hN1 : 152 ≤ N) (hN2 : N ≤ 153)
    (hb1 : 143 ≤ b) (hb2 : b < N) (hrej : RejectSecond N b)
    (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => (Nat.lt_irrefl b) (hlt b hx).2
  have hNC : N ∉ C := fun hx => (Nat.not_lt_of_ge hb2.le) (hlt N hx).2
  have hNbC : N ∉ insert b C := by
    simp only [mem_insert, not_or]
    exact ⟨Nat.ne_of_gt hb2, hNC⟩
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A, card_insert_of_notMem hNbC, card_insert_of_notMem hbC, hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  have haErase : A.erase N = insert b C := erase_insert hNbC
  have hd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_Icc.mpr ⟨by omega, hb2.le⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hctx := rank_context hd hc hmem hN1 hN2 hb1 hb2
    (mem_erase.mpr ⟨Nat.ne_of_lt hb2, hbA⟩) (by
      intro x hx
      rw [haErase] at hx
      exact (mem_insert.mp hx).elim (fun h => h.le) (fun h => (hlt x h).2.le))
  have hst : St A 7 b (afterTwo N b) := by
    refine ⟨C, {b, N}, hC, hCA, ?_, ?_, ?_, fun x hx => (hlt x hx).2⟩
    · exact insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr hmem⟩
    · exact disjoint_left.mpr fun x hx hp =>
        (mem_insert.mp hp).elim (fun h => hbC (h ▸ hx))
          (fun h => hNC (mem_singleton.mp h ▸ hx))
    · exact free_insert (free_insert free_empty (notMem_empty _)) (by simpa using Nat.ne_of_lt hb2)
  exact hrej A hctx hst

end OMA.SumDistinct9.H3

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1.H3 := by
  intro a b C ha1 ha2 hb hba hC hsub _ _ _
  have hrej : OMA.SumDistinct9.H3.RejectSecond a b := by
    interval_cases a
    · exact OMA.SumDistinct9.H3.allSeconds152 b hb hba
    · exact OMA.SumDistinct9.H3.allSeconds153 b hb hba
  exact OMA.SumDistinct9.H3.collide ha1 ha2 hb hba hrej C hC hsub
