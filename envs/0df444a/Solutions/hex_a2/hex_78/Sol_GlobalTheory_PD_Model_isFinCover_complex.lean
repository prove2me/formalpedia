-- Prove2me | solution 1 for GlobalTheory.PD.Model.isFinCover_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:55:08.888749+00:00
-- url     : https://prove2.me/submissions/69ad32cc-878a-4357-a591-2a5d40b90400

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
namespace GlobalTheory.PD.Model
theorem _root_.solution : IsFinCover ℝ ℂ (F := ℝ) (d := 0) (fun _ => (1 : ℝ)) := by
  refine { pd := ?_, fin := inferInstance, smooth := fun i => ?_, sep := inferInstance }
  · exact
      { ne := fun _ => one_ne_zero
        indep := algebraicIndependent_empty_type
        gen := by
          rw [eq_top_iff]
          intro z _
          exact IntermediateField.algebraMap_mem _ z }
  ·
    have htop : rB ℝ ℂ (fun _ : Fin 1 => (1 : ℝ)) {i} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      rw [rB, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      exact (Algebra.IsIntegral.isIntegral (R := ℝ) z).tower_top
    rw [htop]
    have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
    have : Algebra.FinitePresentation ℝ ℂ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
    have : Algebra.Smooth ℝ ℂ := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv Subalgebra.topEquiv.symm
end GlobalTheory.PD.Model
