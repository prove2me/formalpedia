-- Prove2me | solution 1 for LateralTheory.E.E4.LeafOrdAtInfinity_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:18.864049+00:00
-- url     : https://prove2.me/submissions/514b85c5-cb05-4145-9c80-520c4872efed

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Theorems.hex_da.hex_f0.Thm_LateralTheory_E_E4_LeafIntBoth_of
import Theorems.hex_94.hex_54.Thm_LateralTheory_E_E4_LeafOrdAtInfinity_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution (hV : LeafOrdInfHom) (hM : LeafMinpolyCoeff) : LeafOrdAtInfinity :=
  LeafOrdAtInfinity_of hV (LeafIntBoth_of hM)
end LateralTheory.E.E4
