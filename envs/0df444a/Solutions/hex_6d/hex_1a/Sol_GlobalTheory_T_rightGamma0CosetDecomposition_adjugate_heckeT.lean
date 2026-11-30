-- Prove2me | solution 1 for GlobalTheory.T.rightGamma0CosetDecomposition_adjugate_heckeT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:53.337301+00:00
-- url     : https://prove2.me/submissions/e421bc1f-c4ec-4940-9622-ffae9c7358f3

import Mathlib
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightGamma0CosetDecompositionAdjugateHeckeT
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightGamma0CosetDecompositionAdjugateHeckeTStatement
import Theorems.hex_8a.hex_46.Thm_GlobalTheory_EisM_rrep_DT_adj_repT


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
theorem _root_.solution : ∀ L q : ℕ, q.Prime → ¬ q ∣ L → RRep L (DT L q) (fun i => (repT q i).adjugate) := by
  first | exact @GlobalTheory.EisM.rrep_DT_adj_repT | exact GlobalTheory.EisM.rrep_DT_adj_repT | (intros; apply GlobalTheory.EisM.rrep_DT_adj_repT <;> assumption)
end _root_.GlobalTheory.T
