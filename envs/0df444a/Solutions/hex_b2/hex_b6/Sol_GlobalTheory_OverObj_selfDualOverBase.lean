-- Prove2me | solution 1 for GlobalTheory.OverObj.selfDualOverBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:58:17.160131+00:00
-- url     : https://prove2.me/submissions/198d5e9a-ef47-4ffb-9f54-c4992d17c970

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Definitions.hex_57.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeOverColumnBaseLattice
import Theorems.hex_03.hex_35.Thm_GlobalTheory_OverCompare_overLattice_iff_selfDualOverBase
import Theorems.hex_c8.hex_ab.Thm_GlobalTheory_OverLat_overLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OverObj
namespace GlobalTheory.OverObj
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.SelfDualOverBase :=
  GlobalTheory.OverCompare.overLattice_iff_selfDualOverBase.mp GlobalTheory.OverLat.overLattice
end GlobalTheory.OverObj
