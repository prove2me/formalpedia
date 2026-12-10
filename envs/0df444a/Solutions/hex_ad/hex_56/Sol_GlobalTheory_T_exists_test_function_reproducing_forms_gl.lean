-- Prove2me | solution 1 for GlobalTheory.T.exists_test_function_reproducing_forms_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:48:16.539066+00:00
-- url     : https://prove2.me/submissions/47174fe6-3598-405d-8822-47e13b1737bb

import Mathlib
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGl
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGlStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_14.hex_f2.Thm_GlobalTheory_HCSmoothGL_exists_smooth_beta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))) (W : Submodule ℂ (Kinf E a → ℂ)), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∃ β : Lie E a → ℂ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ invSet E a ∧ ∀ φ ∈ formsGL E a L W X N, ∀ g : GA E a, ∫ x, chart φ.1 g x * β x = φ.1 g := by
  first | exact @GlobalTheory.HCSmoothGL.exists_smooth_beta | exact GlobalTheory.HCSmoothGL.exists_smooth_beta | (intros; apply GlobalTheory.HCSmoothGL.exists_smooth_beta <;> assumption)
end _root_.GlobalTheory.T
