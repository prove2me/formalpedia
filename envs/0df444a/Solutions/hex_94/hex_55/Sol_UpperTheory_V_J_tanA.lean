-- Prove2me | solution 1 for UpperTheory.V.J.tanA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T18:53:27.507516+00:00
-- url     : https://prove2.me/submissions/4e4d6ed9-2199-4482-99c4-27642bd2b448

import Definitions.hex_dc.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_TanAOf
import Definitions.hex_ac.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitOf
import Definitions.hex_66.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_OrbitCount
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_TanA
import Theorems.hex_dc.hex_30.Thm_CMDeg_degEq
import Theorems.hex_6a.hex_81.Thm_UpperTheory_V_J_tanA_of
import Theorems.hex_7c.hex_02.Thm_UpperTheory_V_Pr_degEq
import Theorems.hex_d1.hex_47.Thm_UpperTheory_V_Z_J_unitOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V
namespace UpperTheory.V.J
theorem _root_.solution (hP : GC.Hypotheses₂) (hL : Loc.LocalPublishedTheorems) : UpperTheory.V.J.TanA :=
  UpperTheory.V.J.tanA_of hP UpperTheory.V.Pr.degEq (UpperTheory.V.Z.J.unitOf hL)
end UpperTheory.V.J
