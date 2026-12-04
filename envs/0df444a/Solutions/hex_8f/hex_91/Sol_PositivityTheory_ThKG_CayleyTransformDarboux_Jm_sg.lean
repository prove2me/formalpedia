-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.Jm_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:31.278734+00:00
-- url     : https://prove2.me/submissions/c59e4d62-b801-4eb6-b229-e68787e891e4

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Theorems.hex_0c.hex_2d.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_Jm_eq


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
theorem _root_.solution (r s : ℕ) : Jm r s = Matrix.diagonal sg := Jm_eq r s
end PositivityTheory.ThKG.CayleyTransformDarboux
