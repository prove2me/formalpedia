-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_leafHsCont_of__716457804856
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:11.259299+00:00
-- url     : https://prove2.me/submissions/9956c58d-2c4f-4d23-b45e-31d75f85cc94

import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Theorems.hex_23.hex_1c.Thm_LateralTheory_CohomologicalPurity_leafHsFive
import Theorems.hex_d8.hex_76.Thm_LateralTheory_CohomologicalPurity_leafHsCont_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hB : LeafBd) (hE : LeafExc) (hO : LeafOffCont) : LeafHsCont :=
  leafHsCont_of hB hE hO leafHsFive
end LateralTheory.CohomologicalPurity
