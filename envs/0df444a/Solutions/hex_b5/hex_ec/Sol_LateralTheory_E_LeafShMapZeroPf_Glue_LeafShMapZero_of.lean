-- Prove2me | solution 1 for LateralTheory.E.LeafShMapZeroPf.Glue.LeafShMapZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:43.60163+00:00
-- url     : https://prove2.me/submissions/b4c000b3-800b-4103-8595-1d2bd27f8e9b

import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
import Definitions.hex_27.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_LeafShMapZeroOf
import Theorems.hex_75.hex_3c.Thm_LateralTheory_E_LeafShMapZeroPf_Gen_LeafGen_of
import Theorems.hex_05.hex_f5.Thm_LateralTheory_E_LeafShMapZeroPf_LeafShMapZero_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Glue
open LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen
namespace LateralTheory.E.LeafShMapZeroPf.Glue
theorem _root_.solution (hA : EtaleLift') (hG : EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerators) : LeafShMapZero :=
  LateralTheory.E.LeafShMapZeroPf.LeafShMapZero_of hA (LeafGen_of hG)
end LateralTheory.E.LeafShMapZeroPf.Glue
