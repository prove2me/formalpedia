-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killedOccupationAtFirstReset
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:38.077697+00:00
-- url     : https://prove2.me/submissions/78ee46ac-1de5-4547-a931-aac189800ef2

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0a.hex_3f.Thm_Kyprianou_Ch08_StageB_translateDiscountedPositiveTimeIntegralV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- Split a killed path occupation at its first successful upward reset.
No horizon or integrability assumption is needed for the nonnegative reward. -/
theorem solution (q c : ℝ) (V B Z : ℝ≥0 → ℝ)
    (hB : Measurable B) (hZ : Measurable Z) (H U L H' : ℝ≥0∞)
    (hMin : min H U = min L U) (hTie : L = U → U = ⊤)
    (hBefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < U → V t = B t)
    (hAfter : ∀ r : ℝ≥0, U = (r : ℝ≥0∞) → U < L →
      (∀ s, V (r+s) = Z s) ∧ H = U + H') :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    K H V = K (min L U) B +
      (if U < L then ENNReal.ofReal (Real.exp (-q * (U.toNNReal : ℝ))) else 0) * K H' Z := by
  classical
  intro K
  let e (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let f (t : ℝ≥0) := if (t : ℝ≥0∞) < H ∧ c ≤ V t then e t else 0
  let g (t : ℝ≥0) := if (t : ℝ≥0∞) < min L U ∧ c ≤ B t then e t else 0
  let h (t : ℝ≥0) : ℝ≥0∞ := if (t : ℝ≥0∞) < H' ∧ c ≤ Z t then 1 else 0
  have he : Measurable e := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  have hg : Measurable g := Measurable.ite
    ((measurableSet_lt measurable_coe_nnreal_ennreal measurable_const).inter
      (measurableSet_le measurable_const hB)) he measurable_const
  have hh : Measurable h := Measurable.ite
    ((measurableSet_lt measurable_coe_nnreal_ennreal measurable_const).inter
      (measurableSet_le measurable_const hZ)) measurable_const measurable_const
  have hE : (∫⁻ t, e t * h t ∂positiveTimeLebesgue) = K H' Z := by
    apply lintegral_congr
    intro t
    change e t * (if (t : ℝ≥0∞) < H' ∧ c ≤ Z t then 1 else 0) =
      (if (t : ℝ≥0∞) < H' ∧ c ≤ Z t then e t else 0)
    split <;> simp
  have hpre (t : ℝ≥0) (ht : (t : ℝ≥0∞) < U) : f t = g t := by
    have hc : (t : ℝ≥0∞) < H ↔ (t : ℝ≥0∞) < min L U := by
      rw [← hMin, lt_min_iff, and_iff_left ht]
    have heq : ((t : ℝ≥0∞) < H ∧ c ≤ V t) ↔ ((t : ℝ≥0∞) < min L U ∧ c ≤ B t) :=
      and_congr hc (by rw [hBefore t ht])
    by_cases hp : (t : ℝ≥0∞) < H ∧ c ≤ V t
    · exact (if_pos hp).trans (if_pos (heq.mp hp)).symm
    · exact (if_neg hp).trans (if_neg (fun z => hp (heq.mpr z))).symm
  by_cases hs : U < L
  · have hu : U ≠ ⊤ := (hs.trans_le le_top).ne
    let r := U.toNNReal
    have hr : U = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal hu).symm
    obtain ⟨hR, hH⟩ := hAfter r hr hs
    let j (t : ℝ≥0) := if r ≤ t then e t * h (t-r) else 0
    have hj (t : ℝ≥0) : f t = g t + j t := by
      by_cases ht : r ≤ t
      · have hT : (r : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr ht
        have hG : ¬ (t : ℝ≥0∞) < min L U := by rw [hr]; exact not_lt_of_ge ((min_le_right _ _).trans hT)
        have ha : r+(t-r)=t := add_tsub_cancel_of_le ht
        have hEq : (t : ℝ≥0∞) < H ↔ ((t-r : ℝ≥0) : ℝ≥0∞) < H' := by
          conv_lhs => rw [← ha, ENNReal.coe_add, hH, hr, ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
        have hV : V t = Z (t-r) := by rw [← hR (t-r), ha]
        have heq : ((t : ℝ≥0∞) < H ∧ c ≤ V t) ↔
            (((t-r : ℝ≥0) : ℝ≥0∞) < H' ∧ c ≤ Z (t-r)) :=
          and_congr hEq (by rw [hV])
        rw [show g t = 0 from if_neg (fun h => hG h.1), zero_add,
          show j t = e t * h (t-r) from if_pos ht]
        by_cases hp : (t : ℝ≥0∞) < H ∧ c ≤ V t
        · rw [show f t = e t from if_pos hp, show h (t-r) = 1 from if_pos (heq.mp hp), mul_one]
        · rw [show f t = 0 from if_neg hp, show h (t-r) = 0 from if_neg (fun z => hp (heq.mpr z)), mul_zero]
      · have hT : (t : ℝ≥0∞) < U := by rw [hr]; exact ENNReal.coe_lt_coe.mpr (lt_of_not_ge ht)
        rw [hpre t hT, show j t = 0 from if_neg ht, add_zero]
    change (∫⁻ t, f t ∂positiveTimeLebesgue) = (∫⁻ t, g t ∂positiveTimeLebesgue) +
      (if U < L then ENNReal.ofReal (Real.exp (-q * (U.toNNReal : ℝ))) else 0) * K H' Z
    simp_rw [hj]
    rw [lintegral_add_left hg, if_pos hs]
    change _ + (∫⁻ t, if r ≤ t then e t * h (t-r) else 0 ∂positiveTimeLebesgue) = _
    rw [translateDiscountedPositiveTimeIntegralV1 q r h hh, ← hE]
  · have hc : H ≤ U := by
      rcases lt_trichotomy L U with hsL | heL | hsL
      · by_contra! hh'
        rw [min_eq_right hh'.le, min_eq_left hsL.le] at hMin
        exact hsL.ne hMin.symm
      · rw [hTie heL]; exact le_top
      · exact (hs hsL).elim
    have hj (t : ℝ≥0) : f t = g t := by
      by_cases ht : (t : ℝ≥0∞) < U
      · exact hpre t ht
      · have hG : ¬ (t : ℝ≥0∞) < min L U := fun h => ht (h.trans_le (min_le_right _ _))
        have hH : ¬ (t : ℝ≥0∞) < H := fun h => ht (h.trans_le hc)
        exact (if_neg (fun h => hH h.1)).trans (if_neg (fun h => hG h.1)).symm
    change (∫⁻ t, f t ∂positiveTimeLebesgue) = (∫⁻ t, g t ∂positiveTimeLebesgue) +
      (if U < L then ENNReal.ofReal (Real.exp (-q * (U.toNNReal : ℝ))) else 0) * K H' Z
    rw [if_neg hs, zero_mul, add_zero]
    exact lintegral_congr hj
