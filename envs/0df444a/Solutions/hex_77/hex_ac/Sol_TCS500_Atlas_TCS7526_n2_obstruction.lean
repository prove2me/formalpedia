-- Prove2me | solution 1 for TCS500.Atlas.TCS7526.n2_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:12:31.976035+00:00
-- url     : https://prove2.me/submissions/003d593c-8043-46dc-b2fe-da048300762a

-- Probe: the n = 2 boundary. Every two-party access structure admits a perfect
-- one-bit scheme with every share of alphabet size at most 2 (cost at most 1 bit),
-- so no structure at n = 2 is hard at any positive exponent: threshold N >= 3.
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

open Atlas500.B

set_option autoImplicit false

private lemma fin2_cases (v : Fin 2) : v = 0 ∨ v = 1 := by
  have h : v.val < 2 := v.isLt
  have hv : v.val = 0 ∨ v.val = 1 := by omega
  rcases hv with h0 | h1
  · exact Or.inl (Fin.eq_of_val_eq (by simpa using h0))
  · exact Or.inr (Fin.eq_of_val_eq (by simpa using h1))

private lemma logtwo_two : logtwo (2:ℝ) = 1 := by
  rw [logtwo]
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

/-- Pair encoding of functions `Fin 2 → Fin 2`. -/
private def f2 (a b : Fin 2) : Fin 2 → Fin 2 := fun i => if i = 0 then a else b

private lemma f2_zero (a b : Fin 2) : f2 a b 0 = a := by simp [f2]
private lemma f2_one (a b : Fin 2) : f2 a b 1 = b := by simp [f2]

private lemma fun2_ext (f : Fin 2 → Fin 2) : f = f2 (f 0) (f 1) := by
  funext i
  fin_cases i <;> simp [f2]

private lemma f2_ne (a b c d : Fin 2) (h : a ≠ c ∨ b ≠ d) : f2 a b ≠ f2 c d := by
  intro hh
  have h0 : f2 a b 0 = f2 c d 0 := congrFun hh 0
  have h1 : f2 a b 1 = f2 c d 1 := congrFun hh 1
  rw [f2_zero, f2_zero] at h0
  rw [f2_one, f2_one] at h1
  exact h.elim (fun h' => h' h0) (fun h' => h' h1)

private lemma univ_fun2 : (Finset.univ : Finset (Fin 2 → Fin 2)) =
    ({f2 0 0, f2 0 1, f2 1 0, f2 1 1} : Finset (Fin 2 → Fin 2)) := by
  classical
  apply Finset.ext
  intro f
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [fun2_ext f]
  rcases fin2_cases (f 0) with h0 | h0 <;> rcases fin2_cases (f 1) with h1 | h1
  · rw [h0, h1]; exact Or.inl rfl
  · rw [h0, h1]; exact Or.inr (Or.inl rfl)
  · rw [h0, h1]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [h0, h1]; exact Or.inr (Or.inr (Or.inr rfl))

private lemma sum_fun2 (F : (Fin 2 → Fin 2) → ℝ) :
    ∑ x : Fin 2 → Fin 2, F x
      = F (f2 0 0) + F (f2 0 1) + F (f2 1 0) + F (f2 1 1) := by
  rw [univ_fun2]
  have h1 : f2 0 0 ∉ ({f2 0 1, f2 1 0, f2 1 1} : Finset (Fin 2 → Fin 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f2_ne _ _ _ _ (Or.inr (by decide)),
           f2_ne _ _ _ _ (Or.inl (by decide)),
           f2_ne _ _ _ _ (Or.inl (by decide))⟩
  have h2 : f2 0 1 ∉ ({f2 1 0, f2 1 1} : Finset (Fin 2 → Fin 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨f2_ne _ _ _ _ (Or.inl (by decide)),
           f2_ne _ _ _ _ (Or.inl (by decide))⟩
  have h3 : f2 1 0 ∉ ({f2 1 1} : Finset (Fin 2 → Fin 2)) := by
    simp only [Finset.mem_singleton]
    exact f2_ne _ _ _ _ (Or.inr (by decide))
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

/-- Subsets of `Fin 2` are `∅`, `{0}`, `{1}`, `univ`. -/
private lemma finset_cases_2 (A : Finset (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by
  classical
  have hc : A.card ≤ 2 := by
    have h := Finset.card_le_card (Finset.subset_univ A)
    simpa using h
  rcases Nat.lt_or_ge A.card 1 with h | h
  · have h0 : A.card = 0 := by omega
    exact Or.inl (Finset.card_eq_zero.mp h0)
  rcases Nat.lt_or_ge A.card 2 with h2 | h2
  · have h1 : A.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases a
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · right; right; right
    have h2' : A.card = 2 := by omega
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have hsub : A ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hji
      exact hi (hji ▸ hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at hcard
    simp at hcard
    omega

/-- The secret bit as an element of `Fin 2`. -/
private def bit (b : Bool) : Fin 2 := if b then 1 else 0

/-- One-time-pad xor on `Fin 2`. -/
private def bxor (u : Fin 2) (b : Bool) : Fin 2 := if b then (if u = 0 then 1 else 0) else u

/-- Scheme for the structure in which only the full set is authorized. -/
private noncomputable def pFF : Bool → ((i : Fin 2) → Fin 2) → ℝ :=
  fun b x => if x 1 = bxor (x 0) b then (1:ℝ)/2 else 0

/-- Scheme for the structure in which `{0}` and the full set are authorized. -/
private noncomputable def pTF : Bool → ((i : Fin 2) → Fin 2) → ℝ :=
  fun b x => if x 0 = bit b then (1:ℝ)/2 else 0

/-- Scheme for the structure in which `{1}` and the full set are authorized. -/
private noncomputable def pFT : Bool → ((i : Fin 2) → Fin 2) → ℝ :=
  fun b x => if x 1 = bit b then (1:ℝ)/2 else 0

/-- Scheme for the structure in which every nonempty set is authorized. -/
private def pTT : Bool → ((i : Fin 2) → Fin 2) → ℝ :=
  fun b x => if x 0 = bit b ∧ x 1 = bit b then (1:ℝ) else 0

-- Nonnegativity and normalization.

private lemma pFF_nonneg (b : Bool) (x : Fin 2 → Fin 2) : 0 ≤ pFF b x := by
  unfold pFF; split <;> norm_num

private lemma pFF_sum (b : Bool) : ∑ x : Fin 2 → Fin 2, pFF b x = 1 := by
  rw [sum_fun2]
  cases b <;> simp [pFF, f2, bxor] <;> norm_num

private lemma pTF_nonneg (b : Bool) (x : Fin 2 → Fin 2) : 0 ≤ pTF b x := by
  unfold pTF; split <;> norm_num

private lemma pTF_sum (b : Bool) : ∑ x : Fin 2 → Fin 2, pTF b x = 1 := by
  rw [sum_fun2]
  cases b <;> simp [pTF, f2, bit] <;> norm_num

private lemma pFT_nonneg (b : Bool) (x : Fin 2 → Fin 2) : 0 ≤ pFT b x := by
  unfold pFT; split <;> norm_num

private lemma pFT_sum (b : Bool) : ∑ x : Fin 2 → Fin 2, pFT b x = 1 := by
  rw [sum_fun2]
  cases b <;> simp [pFT, f2, bit] <;> norm_num

private lemma pTT_nonneg (b : Bool) (x : Fin 2 → Fin 2) : 0 ≤ pTT b x := by
  unfold pTT; split <;> norm_num

private lemma pTT_sum (b : Bool) : ∑ x : Fin 2 → Fin 2, pTT b x = 1 := by
  rw [sum_fun2]
  cases b <;> simp [pTT, f2, bit] <;> norm_num

-- Marginal sums over one coordinate (needed for the privacy conditions).

private lemma marg0_FF (b : Bool) (z : Fin 2) :
    ∑ x : Fin 2 → Fin 2, (if x 0 = z then pFF b x else 0) = 1/2 := by
  rw [sum_fun2]
  cases b <;> fin_cases z <;> simp [pFF, f2, bxor] <;> norm_num

private lemma marg1_FF (b : Bool) (z : Fin 2) :
    ∑ x : Fin 2 → Fin 2, (if x 1 = z then pFF b x else 0) = 1/2 := by
  rw [sum_fun2]
  cases b <;> fin_cases z <;> simp [pFF, f2, bxor] <;> norm_num

private lemma marg1_TF (b : Bool) (z : Fin 2) :
    ∑ x : Fin 2 → Fin 2, (if x 1 = z then pTF b x else 0) = 1/2 := by
  rw [sum_fun2]
  cases b <;> fin_cases z <;> simp [pTF, f2, bit] <;> norm_num

private lemma marg0_FT (b : Bool) (z : Fin 2) :
    ∑ x : Fin 2 → Fin 2, (if x 0 = z then pFT b x else 0) = 1/2 := by
  rw [sum_fun2]
  cases b <;> fin_cases z <;> simp [pFT, f2, bit] <;> norm_num

-- View equalities on singleton index sets.

private lemma view_eq_single0 (z : (i : ({0} : Finset (Fin 2))) → Fin ((fun _ : Fin 2 => 2) ↑i))
    (x : Fin 2 → Fin 2) :
    ((fun (i : ({0} : Finset (Fin 2))) => x i) = z) ↔ x 0 = z ⟨0, by simp⟩ := by
  constructor
  · intro h
    simpa using congrFun h ⟨0, by simp⟩
  · intro h
    funext i
    have hi : (i : Fin 2) = 0 := by
      have h' := i.property
      simp only [Finset.mem_singleton] at h'
      exact h'
    have hii : i = (⟨0, by simp⟩ : ({0} : Finset (Fin 2))) := Subtype.ext hi
    rw [hii]
    exact h

private lemma view_eq_single1 (z : (i : ({1} : Finset (Fin 2))) → Fin ((fun _ : Fin 2 => 2) ↑i))
    (x : Fin 2 → Fin 2) :
    ((fun (i : ({1} : Finset (Fin 2))) => x i) = z) ↔ x 1 = z ⟨1, by simp⟩ := by
  constructor
  · intro h
    simpa using congrFun h ⟨1, by simp⟩
  · intro h
    funext i
    have hi : (i : Fin 2) = 1 := by
      have h' := i.property
      simp only [Finset.mem_singleton] at h'
      exact h'
    have hii : i = (⟨1, by simp⟩ : ({1} : Finset (Fin 2))) := Subtype.ext hi
    rw [hii]
    exact h

/-- Privacy at the empty set: the view is a single value. -/
private lemma privacy_empty {p : Bool → ((i : Fin 2) → Fin 2) → ℝ}
    (hs : ∀ b : Bool, ∑ x : Fin 2 → Fin 2, p b x = 1)
    (z : (i : (∅ : Finset (Fin 2))) → Fin 2) :
    ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then p true x else 0)
      = ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then p false x else 0) := by
  have huniq : ∀ (u v : (i : (∅ : Finset (Fin 2))) → Fin 2), u = v := by
    intro u v
    apply funext
    intro i'
    exfalso
    exact Finset.notMem_empty i'.val i'.property
  have h1 : ∑ x : Fin 2 → Fin 2,
      (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then p true x else 0)
      = ∑ x : Fin 2 → Fin 2, p true x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [if_pos (huniq _ z)]
  have h2 : ∑ x : Fin 2 → Fin 2,
      (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then p false x else 0)
      = ∑ x : Fin 2 → Fin 2, p false x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [if_pos (huniq _ z)]
  rw [h1, h2, hs true, hs false]

open Classical in
/-- Only the full set is authorized (one-time pad). -/
theorem perfect_n2_FF (G : Finset (Fin 2) → Prop) (hG : @Access 2 G)
    (h0 : ¬ G {0}) (h1 : ¬ G {1}) :
    Perfect G (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, pFF, fun b x => pFF_nonneg b x, fun b => pFF_sum b, ?_⟩
  intro A
  rcases finset_cases_2 A with rfl | rfl | rfl | rfl
  · -- A = ∅ : privacy
    constructor
    · intro hGA; exact absurd hGA hG.1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pFF true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pFF false x else 0)
      exact privacy_empty (p := pFF) pFF_sum z
  · -- A = {0} : privacy in the first coordinate
    constructor
    · intro hGA; exact absurd hGA h0
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFF true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFF false x else 0)
      have hs : ∀ b : Bool,
          (∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFF b x else 0)) = 1/2 := by
        intro b
        have hstep : (∑ x : Fin 2 → Fin 2,
            (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFF b x else 0))
            = ∑ x : Fin 2 → Fin 2, (if x 0 = z ⟨0, by simp⟩ then pFF b x else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x 0 = z ⟨0, by simp⟩
          · rw [if_pos ((view_eq_single0 z x).mpr hx), if_pos hx]
          · rw [if_neg (fun hh => hx ((view_eq_single0 z x).mp hh)), if_neg hx]
        rw [hstep, marg0_FF]
      rw [hs true, hs false]
  · -- A = {1} : privacy in the second coordinate
    constructor
    · intro hGA; exact absurd hGA h1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pFF true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pFF false x else 0)
      have hs : ∀ b : Bool,
          (∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pFF b x else 0)) = 1/2 := by
        intro b
        have hstep : (∑ x : Fin 2 → Fin 2,
            (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pFF b x else 0))
            = ∑ x : Fin 2 → Fin 2, (if x 1 = z ⟨1, by simp⟩ then pFF b x else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x 1 = z ⟨1, by simp⟩
          · rw [if_pos ((view_eq_single1 z x).mpr hx), if_pos hx]
          · rw [if_neg (fun hh => hx ((view_eq_single1 z x).mp hh)), if_neg hx]
        rw [hstep, marg1_FF]
      rw [hs true, hs false]
  · -- A = univ : authorized, decode from the xor of the shares
    constructor
    · intro _
      refine ⟨fun v => if v ⟨0, by simp⟩ = v ⟨1, by simp⟩ then false else true, ?_⟩
      intro b x hpos
      show (if x 0 = x 1 then false else true) = b
      have hx : x 1 = bxor (x 0) b := by
        by_contra hne
        have hz : pFF b x = 0 := by unfold pFF; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hx]
      cases b
      · simp [bxor]
      · rcases fin2_cases (x 0) with hx0 | hx0 <;> simp [bxor, hx0]
    · intro hng
      exact absurd hG.2.1 hng

open Classical in
/-- `{0}` and the full set are authorized. -/
theorem perfect_n2_TF (G : Finset (Fin 2) → Prop) (hG : @Access 2 G)
    (h0 : G {0}) (h1 : ¬ G {1}) :
    Perfect G (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, pTF, fun b x => pTF_nonneg b x, fun b => pTF_sum b, ?_⟩
  intro A
  rcases finset_cases_2 A with rfl | rfl | rfl | rfl
  · -- A = ∅ : privacy
    constructor
    · intro hGA; exact absurd hGA hG.1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pTF true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pTF false x else 0)
      exact privacy_empty (p := pTF) pTF_sum z
  · -- A = {0} : authorized, decode from the first share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨0, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 0 = (1 : Fin 2) then true else false) = b
      have hx : x 0 = bit b := by
        by_contra hne
        have hz : pTF b x = 0 := by unfold pTF; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hx]
      cases b <;> simp [bit]
    · intro hng
      exact absurd h0 hng
  · -- A = {1} : privacy in the second coordinate
    constructor
    · intro hGA; exact absurd hGA h1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pTF true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pTF false x else 0)
      have hs : ∀ b : Bool,
          (∑ x : Fin 2 → Fin 2, (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pTF b x else 0)) = 1/2 := by
        intro b
        have hstep : (∑ x : Fin 2 → Fin 2,
            (if (fun (i : ({1} : Finset (Fin 2))) => x i) = z then pTF b x else 0))
            = ∑ x : Fin 2 → Fin 2, (if x 1 = z ⟨1, by simp⟩ then pTF b x else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x 1 = z ⟨1, by simp⟩
          · rw [if_pos ((view_eq_single1 z x).mpr hx), if_pos hx]
          · rw [if_neg (fun hh => hx ((view_eq_single1 z x).mp hh)), if_neg hx]
        rw [hstep, marg1_TF]
      rw [hs true, hs false]
  · -- A = univ : decode from the first share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨0, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 0 = (1 : Fin 2) then true else false) = b
      have hx : x 0 = bit b := by
        by_contra hne
        have hz : pTF b x = 0 := by unfold pTF; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hx]
      cases b <;> simp [bit]
    · intro hng
      exact absurd hG.2.1 hng

open Classical in
/-- `{1}` and the full set are authorized. -/
theorem perfect_n2_FT (G : Finset (Fin 2) → Prop) (hG : @Access 2 G)
    (h0 : ¬ G {0}) (h1 : G {1}) :
    Perfect G (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, pFT, fun b x => pFT_nonneg b x, fun b => pFT_sum b, ?_⟩
  intro A
  rcases finset_cases_2 A with rfl | rfl | rfl | rfl
  · -- A = ∅ : privacy
    constructor
    · intro hGA; exact absurd hGA hG.1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pFT true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pFT false x else 0)
      exact privacy_empty (p := pFT) pFT_sum z
  · -- A = {0} : privacy in the first coordinate
    constructor
    · intro hGA; exact absurd hGA h0
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFT true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFT false x else 0)
      have hs : ∀ b : Bool,
          (∑ x : Fin 2 → Fin 2, (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFT b x else 0)) = 1/2 := by
        intro b
        have hstep : (∑ x : Fin 2 → Fin 2,
            (if (fun (i : ({0} : Finset (Fin 2))) => x i) = z then pFT b x else 0))
            = ∑ x : Fin 2 → Fin 2, (if x 0 = z ⟨0, by simp⟩ then pFT b x else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x 0 = z ⟨0, by simp⟩
          · rw [if_pos ((view_eq_single0 z x).mpr hx), if_pos hx]
          · rw [if_neg (fun hh => hx ((view_eq_single0 z x).mp hh)), if_neg hx]
        rw [hstep, marg0_FT]
      rw [hs true, hs false]
  · -- A = {1} : authorized, decode from the second share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨1, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 1 = (1 : Fin 2) then true else false) = b
      have hx : x 1 = bit b := by
        by_contra hne
        have hz : pFT b x = 0 := by unfold pFT; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hx]
      cases b <;> simp [bit]
    · intro hng
      exact absurd h1 hng
  · -- A = univ : decode from the second share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨1, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 1 = (1 : Fin 2) then true else false) = b
      have hx : x 1 = bit b := by
        by_contra hne
        have hz : pFT b x = 0 := by unfold pFT; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hx]
      cases b <;> simp [bit]
    · intro hng
      exact absurd hG.2.1 hng

open Classical in
/-- Every nonempty set is authorized; both shares equal the secret. -/
theorem perfect_n2_TT (G : Finset (Fin 2) → Prop) (hG : @Access 2 G)
    (h0 : G {0}) (h1 : G {1}) :
    Perfect G (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, pTT, fun b x => pTT_nonneg b x, fun b => pTT_sum b, ?_⟩
  intro A
  rcases finset_cases_2 A with rfl | rfl | rfl | rfl
  · -- A = ∅ : privacy
    constructor
    · intro hGA; exact absurd hGA hG.1
    · intro _
      intro z
      change ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pTT true x else 0)
        = ∑ x : Fin 2 → Fin 2, (if (fun (i : (∅ : Finset (Fin 2))) => x i) = z then pTT false x else 0)
      exact privacy_empty (p := pTT) pTT_sum z
  · -- A = {0} : decode from the first share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨0, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 0 = (1 : Fin 2) then true else false) = b
      have hc : x 0 = bit b ∧ x 1 = bit b := by
        by_contra hne
        have hz : pTT b x = 0 := by unfold pTT; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hc.1]
      cases b <;> simp [bit]
    · intro hng
      exact absurd h0 hng
  · -- A = {1} : decode from the second share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨1, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 1 = (1 : Fin 2) then true else false) = b
      have hc : x 0 = bit b ∧ x 1 = bit b := by
        by_contra hne
        have hz : pTT b x = 0 := by unfold pTT; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hc.2]
      cases b <;> simp [bit]
    · intro hng
      exact absurd h1 hng
  · -- A = univ : decode from the first share
    constructor
    · intro _
      refine ⟨fun v => if v ⟨0, by simp⟩ = (1 : Fin 2) then true else false, ?_⟩
      intro b x hpos
      show (if x 0 = (1 : Fin 2) then true else false) = b
      have hc : x 0 = bit b ∧ x 1 = bit b := by
        by_contra hne
        have hz : pTT b x = 0 := by unfold pTT; rw [if_neg hne]
        rw [hz] at hpos
        exact lt_irrefl 0 hpos
      rw [hc.1]
      cases b <;> simp [bit]
    · intro hng
      exact absurd hG.2.1 hng

/-- Every two-party access structure admits a perfect scheme whose shares all
have alphabet size at most 2, i.e. cost at most one bit. -/
theorem perfect_scheme_n2 (G : Finset (Fin 2) → Prop) (hG : @Access 2 G) :
    ∃ s : Fin 2 → ℕ, Perfect G s ∧ ∀ i, logtwo (s i) ≤ 1 := by
  by_cases h0 : G {0} <;> by_cases h1 : G {1}
  · exact ⟨fun _ => 2, perfect_n2_TT G hG h0 h1, fun _ => by show logtwo (2:ℝ) ≤ 1; rw [logtwo_two]⟩
  · exact ⟨fun _ => 2, perfect_n2_TF G hG h0 h1, fun _ => by show logtwo (2:ℝ) ≤ 1; rw [logtwo_two]⟩
  · exact ⟨fun _ => 2, perfect_n2_FT G hG h0 h1, fun _ => by show logtwo (2:ℝ) ≤ 1; rw [logtwo_two]⟩
  · exact ⟨fun _ => 2, perfect_n2_FF G hG h0 h1, fun _ => by show logtwo (2:ℝ) ≤ 1; rw [logtwo_two]⟩

/-- No access structure at n = 2 is hard at any positive exponent: the card's
bound 2^{cn} fails at n = 2 for every c > 0. -/
theorem TCS500.Atlas.TCS7526.n2_obstruction :
    ∀ c : ℝ, 0 < c → ¬(∃ G : Finset (Fin 2) → Prop, @Atlas500.B.Access 2 G ∧
      ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^(c*(2:ℕ)) ≤ Atlas500.B.logtwo (s i)) := by
  intro c hc
  rintro ⟨G, hG, hhard⟩
  obtain ⟨s, hperf, hsmall⟩ := perfect_scheme_n2 G hG
  obtain ⟨i, hi⟩ := hhard s hperf
  have h1 : logtwo ((s i : ℕ) : ℝ) ≤ 1 := hsmall i
  have h2 : (1:ℝ) < (2:ℝ)^(c*(2:ℕ)) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  linarith

/-- The submitted proof: same type as the target's formal statement
`TCS500.Atlas.TCS7526.n2_obstruction`. -/
theorem solution :
    ∀ c : ℝ, 0 < c → ¬(∃ G : Finset (Fin 2) → Prop, @Atlas500.B.Access 2 G ∧
      ∀ s, Atlas500.B.Perfect G s → ∃ i, (2:ℝ)^(c*(2:ℕ)) ≤ Atlas500.B.logtwo (s i)) :=
  TCS500.Atlas.TCS7526.n2_obstruction

#print axioms TCS500.Atlas.TCS7526.n2_obstruction
#print axioms solution