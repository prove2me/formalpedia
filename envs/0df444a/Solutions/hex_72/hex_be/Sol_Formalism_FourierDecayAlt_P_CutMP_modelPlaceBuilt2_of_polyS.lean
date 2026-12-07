-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_polyS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:37:18.867081+00:00
-- url     : https://prove2.me/submissions/b8a93570-d1d6-435d-b1dc-64ebf91144a0

import Definitions.hex_81.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCModConst
import Definitions.hex_87.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDatumTransit
import Definitions.hex_d0.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCLineNonzero
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_08.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SsnRepOfOpen2
import Definitions.hex_e8.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoExists
import Definitions.hex_33.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SRaiseSNorm
import Definitions.hex_e7.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeConstructionHolds
import Definitions.hex_c9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDone
import Theorems.hex_0c.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_ssnRep_of_polyS
import Theorems.hex_21.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_SSnRep__21db29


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
theorem _root_.solution (hJ : JfSmoothDS) (h : JA.SSn.Rep.Core.TC.PolyRadialS) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_SSnRep hJ (JA.SSn.Rep.ssnRep_of_polyS h)
end Formalism.FourierDecayAlt.P.CutMP
