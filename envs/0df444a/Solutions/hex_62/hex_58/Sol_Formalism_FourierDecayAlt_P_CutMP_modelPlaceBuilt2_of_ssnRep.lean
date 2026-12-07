-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_ssnRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:51.093981+00:00
-- url     : https://prove2.me/submissions/48732ab8-221c-43dd-8a5e-2b3885079215

import Definitions.hex_17.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapShared
import Definitions.hex_ae.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnFinal
import Definitions.hex_4e.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSnChainPf
import Definitions.hex_eb.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeom
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_6c.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLines
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_72.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddScalProof
import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_14.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfBdd
import Definitions.hex_ea.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddDone
import Theorems.hex_1d.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_jABddOpQQ_of_ssnRep
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG
import Theorems.hex_86.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_bdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer) (h : JA.SSn.SSnRep) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_bdd hJ hG (JA.jABddOpQQ_of_ssnRep h)
end Formalism.FourierDecayAlt.P.CutMP
