-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeEtaExist.heckeEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:07:47.285914+00:00
-- url     : https://prove2.me/submissions/864360af-5b91-46b8-a7fd-9638e514fb70

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterEtaCondition
import Theorems.hex_87.hex_16.Thm_GlobalTheory_RawLift_exists_hecke_resEta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeEtaExist
namespace GlobalTheory.CompanionTheory.HeckeEtaExist
theorem _root_.solution : HeckeEta :=
  GlobalTheory.RawLift.exists_hecke_resEta
end GlobalTheory.CompanionTheory.HeckeEtaExist
