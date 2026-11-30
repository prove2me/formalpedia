-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.leafDiscSum_ryrx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:28.332658+00:00
-- url     : https://prove2.me/submissions/a6881419-cee5-4647-80d0-4798543d762a

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : DiscreteSimplicialPresheafPreservesCoproducts := fun _ X c ⟨h⟩ =>
  ⟨(isColimitMapCoconeCofanMkEquiv disc X c.inj).1 (isColimitOfPreserves disc h)⟩
end LateralTheory.CohomologicalPurity.TubeCut
