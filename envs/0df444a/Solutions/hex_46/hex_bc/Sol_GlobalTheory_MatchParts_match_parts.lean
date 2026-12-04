-- Prove2me | solution 1 for GlobalTheory.MatchParts.match_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:38:04.447461+00:00
-- url     : https://prove2.me/submissions/d41739f7-e028-483e-a888-f2ab5c43d7ed

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_32.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEq
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_MatchParts_norm_eq
import Theorems.hex_52.hex_3a.Thm_GlobalTheory_MatchParts_inG_imp
import Theorems.hex_d4.hex_c1.Thm_GlobalTheory_MatchParts_inT_imp
import Theorems.hex_5a.hex_3f.Thm_GlobalTheory_MatchParts_ranks_le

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
open GlobalTheory GlobalTheory.MatchParts
namespace GlobalTheory.MatchParts
theorem _root_.solution : AllMatch fun μ g g' => μ.A ∧ g = g' := by
  intro C _ _ _ _ N N' q q' n g g' hn ho h1 hI hI' hT hT' μ
  refine ⟨⟨norm_eq hn ho h1 hI hI' hT hT' μ, fun j p p' h =>
    ⟨⟨inG_imp hn ho h1 hI hI' hT hT' μ j p p' h, inG_imp hn ho h1 hI' hI hT' hT (flip μ) j p' p h⟩,
     ⟨inT_imp hn ho h1 hI hI' hT hT' μ j p p' h, inT_imp hn ho h1 hI' hI hT' hT (flip μ) j p' p h⟩⟩⟩, ?_⟩
  have a := ranks_le hn ho h1 hI hI' hT hT' μ
  have b := ranks_le hn ho h1 hI' hI hT' hT (flip μ)
  omega
end GlobalTheory.MatchParts
