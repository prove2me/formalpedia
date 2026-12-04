-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.sg_embB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:39.907621+00:00
-- url     : https://prove2.me/submissions/abe7d35b-20b8-4168-9108-5e5e458faad6

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_76.hex_ac.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Emb_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix sameBlock posC)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution (R S : ℕ) (b) : sg ((embB R S).e b) = sg b := by cases b <;> rfl
end PositivityTheory.ThKG.CayleyTransformDarboux
