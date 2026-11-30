-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.continuous_bilD_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:28.789175+00:00
-- url     : https://prove2.me/submissions/c10320b2-7504-4a84-b121-cb561f80d713

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
import Theorems.hex_f0.hex_49.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_natCast_le_infty
import Theorems.hex_99.hex_72.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_bilD_eq
import Theorems.hex_8c.hex_f0.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_continuous_compCLM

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
theorem _root_.solution (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) (m : ℕ) (x : X) :
    Continuous fun v => bilD Ψ B m v x := by
  have h1 : Continuous fun v => B v x := B.continuous.clm_apply continuous_const
  have h2 : Continuous fun v => iteratedFDeriv ℝ m Ψ (B v x) :=
    ((Ψ.smooth ⊤).continuous_iteratedFDeriv (natCast_le_infty m)).comp h1
  have h3 : Continuous fun v => (fun _ : Fin m => B v) := continuous_pi fun _ => B.continuous
  have h := (continuous_compCLM (V := V) (X := X) m).comp (h2.prodMk h3)
  refine h.congr fun v => ?_
  exact (bilD_eq Ψ B m v x).symm
end UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
