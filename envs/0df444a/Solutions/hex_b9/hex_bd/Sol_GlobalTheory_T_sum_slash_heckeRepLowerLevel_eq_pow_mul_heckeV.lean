-- Prove2me | solution 1 for GlobalTheory.T.sum_slash_heckeRepLowerLevel_eq_pow_mul_heckeV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:46.951423+00:00
-- url     : https://prove2.me/submissions/370faa33-17e2-49c8-8a2c-e4ceb2c6dd9f

import Mathlib
import Definitions.hex_fd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumSlashHeckeRepLowerLevelEqPowMulHeckeV
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_10.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumSlashHeckeRepLowerLevelEqPowMulHeckeVStatement
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_EisM_adjU_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k N l : ℕ) (ε : DirichletCharacter ℂ N) (h : ℕ → ℂ), 1 ≤ k → 0 < l → MF k N (ch ε) h → ∀ τ : ℍ, ∑ j : Fin l, slz k (repL (N * l) l (some j)) (qs h) τ = (l : ℂ) ^ k * qs (Vo l h) τ := by
  first | exact @GlobalTheory.EisM.adjU_sum | exact GlobalTheory.EisM.adjU_sum | (intros; apply GlobalTheory.EisM.adjU_sum <;> assumption)
end _root_.GlobalTheory.T
