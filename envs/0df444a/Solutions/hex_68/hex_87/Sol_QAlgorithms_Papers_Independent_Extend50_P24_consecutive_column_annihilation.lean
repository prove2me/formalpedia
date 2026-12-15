-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P24.consecutive_column_annihilation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:32:37.315465+00:00
-- url     : https://prove2.me/submissions/d396bd13-2317-42e7-800e-6619a72921bc

import Definitions.hex_39.hex_41.Def_QAlgorithms_Papers_Independent_Extend50_P24

noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Extend50.P24

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Renew46.P26 (boxContent)

namespace ColAnnAux

variable {n : ℕ} {lambda : YoungDiagram}

/-- row of a label -/
abbrev rw' (T : StandardTableau n lambda) (x : Fin n) : ℕ := (T.val x).val.1
/-- column of a label -/
abbrev cl (T : StandardTableau n lambda) (x : Fin n) : ℕ := (T.val x).val.2

lemma cell_ext (T : StandardTableau n lambda) {x y : Fin n}
    (h1 : rw' T x = rw' T y) (h2 : cl T x = cl T y) : x = y := by
  apply T.val.injective
  apply Subtype.ext
  exact Prod.ext h1 h2

lemma row_le (T : StandardTableau n lambda) {x y : Fin n}
    (h1 : rw' T x = rw' T y) (h2 : cl T x ≤ cl T y) : x ≤ y := by
  rcases h2.lt_or_eq with h | h
  · exact le_of_lt ((T.property x y).1 h1 h)
  · exact le_of_eq (cell_ext T h1 h)

lemma col_le (T : StandardTableau n lambda) {x y : Fin n}
    (h1 : cl T x = cl T y) (h2 : rw' T x ≤ rw' T y) : x ≤ y := by
  rcases h2.lt_or_eq with h | h
  · exact le_of_lt ((T.property x y).2 h1 h)
  · exact le_of_eq (cell_ext T h h1)

/-- the label at a cell -/
def labelAt (T : StandardTableau n lambda) (c : ℕ × ℕ) (hc : c ∈ lambda) : Fin n :=
  T.val.symm ⟨c, hc⟩

lemma labelAt_cell (T : StandardTableau n lambda) (c : ℕ × ℕ) (hc : c ∈ lambda) :
    (T.val (labelAt T c hc)).val = c := by
  simp [labelAt]

lemma le_of_cells (T : StandardTableau n lambda) {x y : Fin n}
    (h1 : rw' T x ≤ rw' T y) (h2 : cl T x ≤ cl T y) : x ≤ y := by
  have hm : (rw' T x, cl T y) ∈ lambda :=
    lambda.up_left_mem h1 le_rfl (by simpa using (T.val y).property)
  obtain ⟨w, hw⟩ : ∃ w, (T.val w).val = (rw' T x, cl T y) := ⟨_, labelAt_cell T _ hm⟩
  have a : x ≤ w := row_le T (by simp [rw', hw]) (by simp [cl, hw, h2])
  have b : w ≤ y := col_le T (by simp [cl, hw]) (by simp [rw', hw, h1])
  exact a.trans b

lemma content_ne_one (T : StandardTableau n lambda) {k k1 : Fin n} (hk : k1.val = k.val + 1)
    (hr : rw' T k ≠ rw' T k1) (hc : cl T k ≠ cl T k1) :
    (boxContent (T.val k1).val - boxContent (T.val k).val : ℤ) ≠ 1 := by
  intro h
  simp only [boxContent] at h
  rcases Nat.lt_or_gt_of_ne hr with h1 | h1
  · -- row k < row k1: column of k1 ≥ col k + 2
    have hc2 : cl T k + 1 ≤ cl T k1 := by simp only [cl, rw'] at *; omega
    have hm : (rw' T k, cl T k + 1) ∈ lambda :=
      lambda.up_left_mem (le_of_lt h1) hc2 (by simpa using (T.val k1).property)
    obtain ⟨m, hw⟩ : ∃ m, (T.val m).val = (rw' T k, cl T k + 1) := ⟨_, labelAt_cell T _ hm⟩
    have a : k < m := (T.property k m).1 (by simp [rw', hw]) (by simp [hw])
    have b : m ≤ k1 := le_of_cells T (by simp only [rw', hw]; exact le_of_lt h1) (by simp only [cl, hw]; exact hc2)
    have b' : m ≠ k1 := by
      intro e; rw [e] at hw; simp only [rw'] at h1; rw [hw] at h1; simp at h1
    have := lt_of_le_of_ne b b'
    rw [Fin.lt_def] at a this
    omega
  · have hc2 : cl T k1 ≤ cl T k := by simp only [cl, rw'] at *; omega
    have := le_of_cells T (le_of_lt h1) hc2
    rw [Fin.le_def] at this
    omega

lemma swap_lt {k k1 x y : Fin n} (hk : k1.val = k.val + 1)
    (h : Equiv.swap k k1 x < Equiv.swap k k1 y)
    (h1 : ¬ (x = k ∧ y = k1)) (h2 : ¬ (x = k1 ∧ y = k)) : x < y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  simp only [Fin.lt_def, Fin.ext_iff] at *
  split_ifs at h <;> simp_all <;> omega

/-- swap the labels k, k+1 -/
def swapTab (T : StandardTableau n lambda) {k k1 : Fin n} (hk : k1.val = k.val + 1)
    (hr : rw' T k ≠ rw' T k1) (hc : cl T k ≠ cl T k1) : StandardTableau n lambda :=
  ⟨(Equiv.swap k k1).trans T.val, by
    intro x y
    simp only [Equiv.trans_apply]
    constructor
    · intro e l
      have := (T.property _ _).1 e l
      apply swap_lt hk this
      · rintro ⟨rfl, rfl⟩; simp at e; exact hr e.symm
      · rintro ⟨rfl, rfl⟩; simp at e; exact hr e
    · intro e l
      have := (T.property _ _).2 e l
      apply swap_lt hk this
      · rintro ⟨rfl, rfl⟩; simp at e; exact hc e.symm
      · rintro ⟨rfl, rfl⟩; simp at e; exact hc e⟩

lemma swapTab_apply (T : StandardTableau n lambda) {k k1 : Fin n} (hk : k1.val = k.val + 1)
    (hr : rw' T k ≠ rw' T k1) (hc : cl T k ≠ cl T k1) (x : Fin n) :
    (swapTab T hk hr hc).val x = T.val (Equiv.swap k k1 x) := rfl


section Alg

variable (Y : YoungModel n lambda) (A : Finset (Fin n))

lemma swap_mem {k k1 : Fin n} (hk : k ∈ A) (hk1 : k1 ∈ A) :
    ∀ i, i ∉ A → Equiv.swap k k1 i = i := by
  intro i hi
  apply Equiv.swap_apply_of_ne_of_ne <;> rintro rfl <;> contradiction

lemma P_mul_swap {k k1 : Fin n} (hk : k ∈ A) (hk1 : k1 ∈ A) :
    subgroupSum Y A * Y.rho (Equiv.swap k k1) = subgroupSum Y A := by
  have hs := swap_mem A hk hk1
  unfold subgroupSum
  rw [Finset.sum_mul]
  simp only [← map_mul]
  refine Finset.sum_equiv (Equiv.mulRight (Equiv.swap k k1)) ?_ ?_
  · intro g
    simp only [permutationsOn, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    constructor
    · intro h i hi; rw [hs i hi]; exact h i hi
    · intro h i hi; have := h i hi; rwa [hs i hi] at this
  · intro g _; rfl

lemma P_entry {k k1 : Fin n} (hk : k ∈ A) (hk1 : k1 ∈ A) (U V : StandardTableau n lambda) :
    subgroupSum Y A U V =
      ∑ W, subgroupSum Y A U W * Y.rho (Equiv.swap k k1) W V := by
  have := congrFun (congrFun (P_mul_swap Y A hk hk1) U) V
  rw [Matrix.mul_apply] at this
  exact this.symm

lemma zero_of_samecol (T : StandardTableau n lambda) {k k1 : Fin n}
    (hk1 : k1.val = k.val + 1) (hkA : k ∈ A) (hk1A : k1 ∈ A) (hc : cl T k = cl T k1) :
    ∀ U, subgroupSum Y A U T = 0 := by
  intro U
  have hr : ¬ (T.val k).val.1 = (T.val k1).val.1 := by
    intro h
    have := cell_ext T h hc
    rw [Fin.ext_iff] at this; omega
  have hc' : (T.val k).val.2 = (T.val k1).val.2 := hc
  have e := P_entry Y A hkA hk1A U T
  simp only [Y.generators k k1 hk1, youngCoefficient, hr, hc', if_false, if_true,
    mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at e
  linear_combination (1/2 : ℂ) * e

lemma zero_of_swap (T : StandardTableau n lambda) {k k1 : Fin n}
    (hk1 : k1.val = k.val + 1) (hkA : k ∈ A) (hk1A : k1 ∈ A)
    (hr : rw' T k ≠ rw' T k1) (hc : cl T k ≠ cl T k1)
    (h' : ∀ U, subgroupSum Y A U (swapTab T hk1 hr hc) = 0) :
    ∀ U, subgroupSum Y A U T = 0 := by
  intro U
  have hr' : ¬ (T.val k).val.1 = (T.val k1).val.1 := hr
  have hc' : ¬ (T.val k).val.2 = (T.val k1).val.2 := hc
  set T' := swapTab T hk1 hr hc with hT'
  have hTT : T' ≠ T := by
    intro h
    have : T'.val k = T.val k := by rw [h]
    rw [swapTab_apply, Equiv.swap_apply_left] at this
    have := T.val.injective this
    rw [Fin.ext_iff] at this; omega
  have hiff : ∀ W : StandardTableau n lambda,
      (W.val = (Equiv.swap k k1).trans T.val) ↔ W = T' := by
    intro W
    constructor
    · intro h; exact Subtype.ext h
    · intro h; rw [h]; rfl
  have e := P_entry Y A hkA hk1A U T
  simp only [Y.generators k k1 hk1, youngCoefficient, hr', hc', if_false, hiff] at e
  set a : ℂ := (((((boxContent (T.val k1).val - boxContent (T.val k).val : ℤ) : ℝ))⁻¹ : ℝ) : ℂ)
    with ha
  set b : ℂ := ((Real.sqrt (1 - (((boxContent (T.val k1).val -
      boxContent (T.val k).val : ℤ) : ℝ))⁻¹ ^ 2) : ℝ) : ℂ) with hb
  have hsplit : ∀ W : StandardTableau n lambda,
      (if W = T then a else if W = T' then b else 0) =
        (if W = T then a else 0) + (if W = T' then b else 0) := by
    intro W
    by_cases h1 : W = T
    · subst h1; simp [hTT.symm]
    · simp [h1]
  simp only [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, h' U] at e
  have hne : a ≠ 1 := by
    intro h
    rw [ha] at h
    have h2 : ((((boxContent (T.val k1).val - boxContent (T.val k).val : ℤ) : ℝ))⁻¹ : ℝ) = 1 := by
      exact_mod_cast h
    rw [inv_eq_one] at h2
    exact content_ne_one T hk1 hr hc (by exact_mod_cast h2)
  have : subgroupSum Y A U T * (1 - a) = 0 := by linear_combination e
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h).symm hne


theorem main_ind (hA : IsConsecutive A) : ∀ d, ∀ (T : StandardTableau n lambda) (i j : Fin n),
    i < j → j.val - i.val = d → i ∈ A → j ∈ A → cl T i = cl T j →
    ∀ U, subgroupSum Y A U T = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro T i j hij hd hiA hjA hcol
  have inner : ∀ e, ∀ (T : StandardTableau n lambda) (k : Fin n), i ≤ k → k < j →
      j.val - k.val = e → rw' T k = rw' T i → cl T i = cl T j →
      ∀ U, subgroupSum Y A U T = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ihe =>
    intro T k hik hkj he hrow hcol
    have hik' := Fin.le_def.mp hik
    have hkj' := Fin.lt_def.mp hkj
    have hk1lt : k.val + 1 < n := by have := j.isLt; omega
    set k1 : Fin n := ⟨k.val + 1, hk1lt⟩ with hk1def
    have hk1 : k1.val = k.val + 1 := rfl
    have hkA : k ∈ A := hA i hiA j hjA k hik (le_of_lt hkj)
    have hk1j : k1 ≤ j := by rw [Fin.le_def]; omega
    have hk1A : k1 ∈ A := hA i hiA j hjA k1 (by rw [Fin.le_def]; omega) hk1j
    have hij' : i ≠ j := ne_of_lt (lt_of_le_of_lt hik hkj)
    have hrij : rw' T i ≠ rw' T j := fun h => hij' (cell_ext T h hcol)
    by_cases hr : rw' T k = rw' T k1
    · have hk1j' : k1 ≠ j := by
        intro h; apply hrij; rw [← hrow, hr, h]
      have hk1j'' : k1 < j := lt_of_le_of_ne hk1j hk1j'
      have := Fin.lt_def.mp hk1j''
      exact ihe (j.val - k1.val) (by omega) T k1 (by rw [Fin.le_def]; omega) hk1j'' rfl
        (by rw [← hr, hrow]) hcol
    · by_cases hc : cl T k = cl T k1
      · exact zero_of_samecol Y A T hk1 hkA hk1A hc
      · apply zero_of_swap Y A T hk1 hkA hk1A hr hc
        have happ := swapTab_apply T hk1 hr hc
        have hkk1 : k ≠ k1 := by intro h; rw [Fin.ext_iff] at h; omega
        by_cases hki : k = i
        · subst hki
          have hjk1 : j ≠ k1 := by
            intro h; apply hc; rw [hcol, h]
          have hjk : j ≠ k := hij'.symm
          have hk1j'' : k1 < j := lt_of_le_of_ne hk1j hjk1.symm
          have := Fin.lt_def.mp hk1j''
          refine ihd (j.val - k1.val) (by omega) _ k1 j hk1j'' rfl hk1A hjA ?_
          simp only [cl, happ, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hjk hjk1]
          exact hcol
        · have hik2 : i < k := lt_of_le_of_ne hik (Ne.symm hki)
          have hik2' := Fin.lt_def.mp hik2
          have hik1 : i ≠ k1 := by intro h; rw [Fin.ext_iff] at h; omega
          by_cases hjk : k1 = j
          · refine ihd (k.val - i.val) (by omega) _ i k hik2 rfl hiA hkA ?_
            simp only [cl, happ, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hik1]
            rw [hjk]; exact hcol
          · have hk1j'' : k1 < j := lt_of_le_of_ne hk1j hjk
            have := Fin.lt_def.mp hk1j''
            have hjk' : j ≠ k := by intro h; rw [Fin.ext_iff] at h; omega
            refine ihe (j.val - k1.val) (by omega) _ k1 (by rw [Fin.le_def]; omega) hk1j'' rfl
              ?_ ?_
            · simp only [rw', happ, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hik1]
              exact hrow
            · simp only [cl, happ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) hik1,
                Equiv.swap_apply_of_ne_of_ne hjk' (Ne.symm hjk)]
              exact hcol
  exact inner _ T i (le_refl i) hij rfl rfl hcol

end Alg

end ColAnnAux

open ColAnnAux in
theorem solution
    {n : ℕ} {lambda : YoungDiagram} (Y : YoungModel n lambda)
    (A : Finset (Fin n)) (hA : IsConsecutive A) (T : StandardTableau n lambda)
    (hcollision : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ (T.val i).val.2 = (T.val j).val.2) :
    QAlgorithms.act (subgroupSum Y A) (QAlgorithms.ket T) = 0 := by
  obtain ⟨i, hi, j, hj, hne, hc⟩ := hcollision
  have key : ∀ U, subgroupSum Y A U T = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact main_ind Y A hA _ T i j h rfl hi hj hc
    · exact main_ind Y A hA _ T j i h rfl hj hi hc.symm
  ext U
  simp [QAlgorithms.act, QAlgorithms.ket, Matrix.mulVec, dotProduct, key]
