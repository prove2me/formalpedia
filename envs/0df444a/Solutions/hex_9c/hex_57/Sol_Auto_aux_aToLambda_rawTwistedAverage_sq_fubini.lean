-- Prove2me | solution 1 for Auto.aux_aToLambda.rawTwistedAverage_sq_fubini
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:47.80011+00:00
-- url     : https://prove2.me/submissions/66382abb-ca9f-45ef-9b17-c93cdd4bd742

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_14.hex_88.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    Integrable (fun x => rawTwistedAverage phi f x ^ 2) ∧
      (∫ x, rawTwistedAverage phi f x ^ 2) =
        ∫ q, rawTwistedSquareIntegrand phi f q := by
  have hI : Integrable (rawTwistedSquareIntegrand phi f) :=
    rawTwistedSquareIntegrand_integrable phi f
  have hIprod : Integrable (rawTwistedSquareIntegrand phi f)
      ((volume : Measure (RealVector (d + 1))).prod (volume : Measure (ℝ × ℝ))) := by
    simpa only [Measure.volume_eq_prod] using hI
  have hinner := hIprod.integral_prod_left
  have hinnerEq (x : RealVector (d + 1)) :
      (∫ y : ℝ × ℝ, rawTwistedSquareIntegrand phi f (x, y)) =
        rawTwistedAverage phi f x ^ 2 := by
    unfold rawTwistedSquareIntegrand rawTwistedAverage
    change (∫ y : ℝ × ℝ,
      rawTwistedFactor phi f x y.1 * rawTwistedFactor phi f x y.2) = _
    rw [show (∫ y : ℝ × ℝ,
      rawTwistedFactor phi f x y.1 * rawTwistedFactor phi f x y.2) =
        (∫ r : ℝ, rawTwistedFactor phi f x r) *
          (∫ r : ℝ, rawTwistedFactor phi f x r) by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod_mul (rawTwistedFactor phi f x) (rawTwistedFactor phi f x))]
    ring
  have hsq : Integrable (fun x => rawTwistedAverage phi f x ^ 2) := by
    refine hinner.congr ?_
    filter_upwards [] with x
    exact hinnerEq x
  refine ⟨hsq, ?_⟩
  calc
    (∫ x, rawTwistedAverage phi f x ^ 2) =
        ∫ x, ∫ y : ℝ × ℝ, rawTwistedSquareIntegrand phi f (x, y) := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact (hinnerEq x).symm
    _ = ∫ q, rawTwistedSquareIntegrand phi f q := by
      simpa only [Measure.volume_eq_prod] using
        (integral_prod (rawTwistedSquareIntegrand phi f) hIprod).symm
end Auto.aux_aToLambda
