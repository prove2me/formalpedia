-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.bilD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:00.226404+00:00
-- url     : https://prove2.me/submissions/e95fc065-a497-480e-a0b6-faff00259ee3

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Theorems.hex_f0.hex_49.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_natCast_le_infty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
namespace UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
theorem _root_.solution (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) (m : ℕ) (v : V) (x : X) :
    bilD Ψ B m v x = (iteratedFDeriv ℝ m Ψ (B v x)).compContinuousLinearMap fun _ => B v :=
  (B v).iteratedFDeriv_comp_right (Ψ.smooth ⊤) x (natCast_le_infty m)
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
