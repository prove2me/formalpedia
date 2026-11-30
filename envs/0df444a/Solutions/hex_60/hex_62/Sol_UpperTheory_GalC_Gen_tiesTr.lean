-- Prove2me | solution 1 for UpperTheory.GalC.Gen.tiesTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:52:40.935361+00:00
-- url     : https://prove2.me/submissions/5489c6d8-1c10-475f-8a13-6fd1a2ac9190

import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta
import Theorems.hex_ec.hex_97.Thm_UpperTheory_GalC_Gen_buDefQ_eta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Gen
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.HeightCounting
variable {D : D7} (Λ : Raw D)
set_option maxHeartbeats 1600000
namespace UpperTheory.GalC.Gen
theorem _root_.solution (h : Ties D) (k : TwCoverPair Λ.rec') : Ties Λ.rec' := { h with bu_def := buDefQ_eta Λ h.bu_def, tw_cover := k }
end UpperTheory.GalC.Gen
