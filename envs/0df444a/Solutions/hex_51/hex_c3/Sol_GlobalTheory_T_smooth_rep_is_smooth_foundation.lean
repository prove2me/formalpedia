-- Prove2me | solution 1 for GlobalTheory.T.smooth_rep_is_smooth_foundation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:51:26.417128+00:00
-- url     : https://prove2.me/submissions/8e11c6ef-d706-4b38-a7cb-6fa6d0828cd1

import Mathlib
import Definitions.hex_ce.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundation
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_96.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothRepIsSmoothFoundationStatement
import Theorems.hex_1f.hex_6a.Thm_GlobalTheory_CompanionTheory_SmoothTransfer_isSmooth_found


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → GroundTheory.Automorphic.IsSmooth π := by
  first | exact @GlobalTheory.CompanionTheory.SmoothTransfer.isSmooth_found | exact GlobalTheory.CompanionTheory.SmoothTransfer.isSmooth_found | (intros; apply GlobalTheory.CompanionTheory.SmoothTransfer.isSmooth_found <;> assumption)
end _root_.GlobalTheory.T
