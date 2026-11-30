-- Prove2me | solution 1 for Auto.aux_aToLambda.globalChange_integral_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:21:51.969429+00:00
-- url     : https://prove2.me/submissions/691c48da-d27f-4873-9464-5755ff9637ca

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_75.hex_48.Thm_Auto_aux_aToLambda_globalChange_measurePreserving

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
theorem _root_.solution (d : ℕ)
    (g : RealVector (d + 1) × (ℝ × ℝ) → ℝ)
    (hg : Integrable g) :
    (∫ q, g (globalChange d q)) = ∫ q, g q := by
  let h := globalChange_measurePreserving d
  have hmeas : AEStronglyMeasurable g (Measure.map (globalChange d) volume) := by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  calc
    (∫ q, g (globalChange d q)) =
        ∫ q, g q ∂Measure.map (globalChange d) volume :=
      (MeasureTheory.integral_map h.measurable.aemeasurable hmeas).symm
    _ = ∫ q, g q := by rw [h.map_eq]
end Auto.aux_aToLambda
