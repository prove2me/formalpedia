-- Prove2me | solution 1 for GlobalTheory.T.thetaRecognition_labels_agree_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:56.167813+00:00
-- url     : https://prove2.me/submissions/3f45c5f0-0791-46f6-aaf5-eccd919f76f4

import Mathlib
import Definitions.hex_d2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionLabelsAgreeOfIso
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_81.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionLabelsAgreeOfIsoStatement
import Theorems.hex_52.hex_09.Thm_GlobalTheory_LabelsAgree_main
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllMatch fun {_} _ {N} {N'} {_} μ _ _ => μ.A → ∀ J : NumD.Iso N N', μ.B J.e → μ.OnG J → (J.lam : _) = μ.c₀ → μ.OnQ J := by
  first | exact @GlobalTheory.LabelsAgree.main | exact GlobalTheory.LabelsAgree.main | (intros; apply GlobalTheory.LabelsAgree.main <;> assumption)
end _root_.GlobalTheory.T
