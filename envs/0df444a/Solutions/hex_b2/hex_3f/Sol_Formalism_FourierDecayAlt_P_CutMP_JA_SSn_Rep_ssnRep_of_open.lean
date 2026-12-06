-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.ssnRep_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:38.631005+00:00
-- url     : https://prove2.me/submissions/b54c1c6c-2c34-48ad-bf9e-4cb7554bd57d

import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_5a.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCoreAsm
import Definitions.hex_c4.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsm
import Definitions.hex_3e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThConstAsmS
import Definitions.hex_37.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepPolyFinish
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_0a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSF
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
import Definitions.hex_77.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepTop
import Theorems.hex_15.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_thConst_of_open
import Theorems.hex_c9.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_theta_gauge_constancy_holds
import Theorems.hex_be.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_datum_unit_norm_holds
import Theorems.hex_78.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_second_shift_representation_assembly
import Theorems.hex_9d.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_gauge_lines_holds
import Theorems.hex_d7.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_quadratic_second_shift_form
import Theorems.hex_92.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_second_shift_entry_holds
import Theorems.hex_ca.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_second_shift_pointwise_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
theorem _root_.solution (hPE : PRho.PRhoExists) (hTF : ThtFacts) (hMC : Core.TC.ModConst)
    (hLN : Core.TC.LineNonzero) (hPoly : Core.TC.PolyRadial ∨ Core.TC.PolyRadialS) : SSnRep :=
  second_shift_representation_assembly hPE Formalism.FourierDecayAlt.P.CutMP.JA.gauge_lines_holds hTF datum_unit_norm_holds
    (Core.theta_gauge_constancy_holds Formalism.FourierDecayAlt.P.CutMP.JA.quadratic_second_shift_form Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_pointwise_holds
      (thConst_of_open hMC hLN hPoly) Formalism.FourierDecayAlt.P.CutMP.JA.second_shift_entry_holds hPE Formalism.FourierDecayAlt.P.CutMP.JA.gauge_lines_holds
      datum_unit_norm_holds)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
