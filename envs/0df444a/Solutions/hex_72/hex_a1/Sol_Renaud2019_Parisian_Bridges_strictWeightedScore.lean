-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.strictWeightedScore
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:13.488827+00:00
-- url     : https://prove2.me/submissions/e5694a23-c67a-40e9-ab17-96b7307ce38a

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set

noncomputable section
set_option autoImplicit false

/-- The exponentially averaged slope is strictly positive wherever the
underlying increasing function is not already constant on the right. -/
theorem solution (W Z : ℝ → ℝ) (p θ x : ℝ)
    (hp : 0 < p) (hθ : 0 < θ) (hx : 0 ≤ x)
    (hmon : MonotoneOn W (Ici 0))
    (hL : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (x+y)) (Ioi 0))
    (hZ : Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)))
    (hstrict : ∃ t, x < t ∧ W x < W t) :
    0 < θ*Z x-p*W x := by
  obtain ⟨t, hxt, hWxt⟩ := hstrict
  let E (y : ℝ) := Real.exp (-θ*y)
  let F (y : ℝ) := E y*W (x+y)
  let G (y : ℝ) := W x*E y
  let D (y : ℝ) := F y-G y
  have hE : IntegrableOn E (Ioi 0) := exp_neg_integrableOn_Ioi 0 hθ
  have hG : IntegrableOn G (Ioi 0) := hE.const_mul _
  have hDI : IntegrableOn D (Ioi 0) := hL.sub hG
  have hD (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 0 ≤ D y := by
    dsimp [D,F,G]
    rw [mul_comm (W x) (E y),←mul_sub]
    have hy' : 0 < y := hy
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hmon hx (show 0 ≤ x+y by linarith)
      (by linarith)))
  have hDs : Ioi (t-x) ⊆ Function.support D := by
    intro y hy
    have hy' : t-x < y := hy
    have hxy : W x < W (x+y) := hWxt.trans_le (hmon (hx.trans hxt.le)
      (show 0 ≤ x+y by linarith) (by linarith))
    apply ne_of_gt
    dsimp [D,F,G]
    rw [mul_comm (W x) (E y),←mul_sub]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hxy)
  have hμ : 0 < (volume.restrict (Ioi (0 : ℝ))) (Function.support D) := by
    apply lt_of_lt_of_le _ (measure_mono hDs)
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr
      (Ioi_subset_Ioi (sub_nonneg.mpr hxt.le))]
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hDAe : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hD y hy
  have hDpos : 0 < ∫ y in Ioi (0 : ℝ), D y :=
    (integral_pos_iff_support_of_nonneg_ae hDAe hDI).2 hμ
  have hEval : (∫ y in Ioi (0 : ℝ), E y) = θ⁻¹ := by
    simpa [E] using integral_exp_mul_Ioi (neg_neg_of_pos hθ) (0 : ℝ)
  rw [show (∫ y in Ioi (0 : ℝ), D y) = (∫ y in Ioi (0 : ℝ), F y) -
      W x*θ⁻¹ by
      change (∫ y in Ioi (0 : ℝ), F y-G y) = _
      have hFI : IntegrableOn F (Ioi 0) := hL
      rw [MeasureTheory.integral_sub hFI hG,
        show G = (fun y => W x*E y) from rfl,
        MeasureTheory.integral_const_mul, hEval] ] at hDpos
  rw [hZ]
  change 0 < θ*(p*(∫ y in Ioi (0 : ℝ), F y))-p*W x
  have heq : θ*p*((∫ y in Ioi (0 : ℝ), F y)-W x*θ⁻¹) =
      θ*(p*(∫ y in Ioi (0 : ℝ), F y))-p*W x := by
    field_simp [hθ.ne']
    <;> ring
  rw [←heq]
  exact mul_pos (mul_pos hθ hp) hDpos
