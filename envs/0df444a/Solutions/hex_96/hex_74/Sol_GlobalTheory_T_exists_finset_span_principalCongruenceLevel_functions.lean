-- Prove2me | solution 1 for GlobalTheory.T.exists_finset_span_principalCongruenceLevel_functions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:47:02.059245+00:00
-- url     : https://prove2.me/submissions/84563a8c-0a2d-473d-970d-d03cd894fe22

import Mathlib
import Definitions.hex_8a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunction
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_5b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunctionStatement
import Theorems.hex_8e.hex_d2.Thm_GlobalTheory_KZ_ES_LevFin_exists_finset_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ M : ℕ, 0 < M → ∃ T : Finset X.K, (∀ x ∈ T, Lev X M x) ∧ ∀ f : X.K, Lev X M f → f ∈ Submodule.span (IntermediateField.adjoin Ω {X.jK}) (T : Set X.K) := by
  first | exact @GlobalTheory.KZ.ES.LevFin.exists_finset_span | exact GlobalTheory.KZ.ES.LevFin.exists_finset_span | (intros; apply GlobalTheory.KZ.ES.LevFin.exists_finset_span <;> assumption)
end _root_.GlobalTheory.T
