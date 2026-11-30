-- Prove2me | solution 1 for LateralTheory.E.MayerVietorisSequence.schPB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:04.516892+00:00
-- url     : https://prove2.me/submissions/afc56df6-c8ed-43b9-bf15-693b7cf3f920

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
namespace LateralTheory.E.MayerVietorisSequence
theorem _root_.solution : SchPB := fun f g => by
  have : PreservesLimitsOfShape WalkingCospan sch := by unfold sch; infer_instance
  infer_instance
end LateralTheory.E.MayerVietorisSequence
