-- Prove2me | solution 1 for GlobalTheory.UnitPerpObj.unitVectorPerp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:20:03.869136+00:00
-- url     : https://prove2.me/submissions/4a9b5bc0-0ef3-41a5-915e-f1fcd966168a

import Mathlib
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerp
import Theorems.hex_2f.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeComplements_UnitVectorPerpAll_unitVectorPerp
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_UnitPerp_unitVectorPerp
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_UnitVectorPerpCompare_unitVectorPerp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitPerpObj
namespace GlobalTheory.UnitPerpObj
theorem _root_.solution (D : Formalism.BasicNotions.D7) : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.UnitVectorPerp D :=
  (GlobalTheory.UnitVectorPerpCompare.unitVectorPerp_iff D).1 (GlobalTheory.UnitPerp.unitVectorPerp D)
end GlobalTheory.UnitPerpObj
