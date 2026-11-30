-- Prove2me | solution 1 for Auto.aux_integralFct_triple_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:47:46.19053+00:00
-- url     : https://prove2.me/submissions/acaf2304-b204-4800-9f4b-09bd7bed1463

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (A : ℝ × ℝ → ℝ)
    (hH : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹)
      ((volume.restrict (Set.Icc 1 2)).prod volume)) :
    0 ≤ ∫ q : ℝ × (ℝ × ℝ),
      A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹
        ∂((volume.restrict (Set.Icc 1 2)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 1 2)
  calc
    (∫ q : ℝ × (ℝ × ℝ), A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹ ∂(μ.prod volume)) =
        ∫ t : ℝ, ∫ xy : ℝ × ℝ, A (t, xy.1) * A (t, xy.2) * t⁻¹ ∂volume ∂μ := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (fun q : ℝ × (ℝ × ℝ) =>
              A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹) hH)
    _ = ∫ t : ℝ, (∫ x : ℝ, A (t, x)) ^ 2 * t⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [integral_mul_const]
      rw [show (∫ xy : ℝ × ℝ, A (t, xy.1) * A (t, xy.2)) =
          (∫ x : ℝ, A (t, x)) * ∫ x : ℝ, A (t, x) by
        simpa only [Measure.volume_eq_prod] using
          integral_prod_mul (fun x : ℝ => A (t, x)) (fun x : ℝ => A (t, x))]
      ring
    _ ≥ 0 := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by linarith [ht.1]))
end Auto
