-- Prove2me | solution 1 for GlobalTheory.T.cuspForm_coeffSeq_exp_decay_at_every_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:32:19.050134+00:00
-- url     : https://prove2.me/submissions/b612b329-8052-46f4-b59e-d013e96c0292

import Mathlib
import Definitions.hex_ee.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormCoeffSeqExpDecayAtEveryCusp
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_c2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormCoeffSeqExpDecayAtEveryCuspStatement
import Theorems.hex_c1.hex_5f.Thm_GlobalTheory_EisM_cusp_decay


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
theorem _root_.solution : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) (γ : SL(2, ℤ)), 1 ≤ k → 0 < L → N ∣ L → CF k L (ch ε) a → ∃ C δ : ℝ, 0 < δ ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖qs a (γ • τ)‖ ^ 2 * (γ • τ).im ^ k ≤ C * Real.exp (-δ * τ.im) := by
  first | exact @GlobalTheory.EisM.cusp_decay | exact GlobalTheory.EisM.cusp_decay | (intros; apply GlobalTheory.EisM.cusp_decay <;> assumption)
end _root_.GlobalTheory.T
