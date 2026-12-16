-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_cuspidalForms_GL_totallyComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:28.389952+00:00
-- url     : https://prove2.me/submissions/1769cd26-1fec-404a-a3af-fe9417352a0b

import Mathlib
import Definitions.hex_6c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplex
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplexStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_68.hex_57.Thm_GlobalTheory_HCF_finiteDimensional_cuspGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ V : Submodule ℂ (Sm E a), V ≤ Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L W X N) → (∀ φ ∈ V, IsCuspidal φ.1) → FiniteDimensional ℂ V := by
  first | exact @GlobalTheory.HCF.finiteDimensional_cuspGL | exact GlobalTheory.HCF.finiteDimensional_cuspGL | (intros; apply GlobalTheory.HCF.finiteDimensional_cuspGL <;> assumption)
end _root_.GlobalTheory.T
