-- Prove2me | solution 1 for UpperTheory.Lit.Car.dualR_of_wbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T10:05:07.811251+00:00
-- url     : https://prove2.me/submissions/1bba2d6c-c9c2-4c1b-9659-2313b1631273

import Definitions.hex_30.hex_3d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_MemOfInduces
import Definitions.hex_66.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CbcCOfCbcc
import Definitions.hex_3f.hex_d3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_DualROfCbcc
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_43.hex_59.Thm_LocalGlobalAboveLAlt_local_global_compatibility_holds
import Theorems.hex_d9.hex_97.Thm_LocalGlobalAboveLAlt_temperedness_transfer_holds
import Theorems.hex_b3.hex_c1.Thm_P2M_UpperTheory_Lit_Car_bridge__39b53e754b89
import Theorems.hex_ef.hex_64.Thm_UpperTheory_Lit_Car_csdSs_of
import Theorems.hex_02.hex_e1.Thm_UpperTheory_Lit_Car_lg_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
namespace UpperTheory.Lit.Car
theorem _root_.solution (hW : PositivityTheory.Pf1.CLGD.K.WBC) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hGK : GlobalTheory.Published.GelfandKazhdanDual)
    (hP : GlobalTheory.Published.GaloisRepOfPolarizedPair) (hB : GlobalTheory.Published.DeRhamPotSemistable) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : DualR :=
  have hG := (bridge' hGK).2 hP
  ⟨lg_of (LocalGlobalAboveLAlt.local_global_compatibility_holds hW hG hB hL hJ) (LocalGlobalAboveLAlt.temperedness_transfer_holds hW hG hB hL hJ),
    csdSs_of hF hGK hG hB (LocalGlobalAboveLAlt.local_global_compatibility_holds hW hG hB hL hJ)⟩
end UpperTheory.Lit.Car
