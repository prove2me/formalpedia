-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.thmPActualOfZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:05.427315+00:00
-- url     : https://prove2.me/submissions/8ba6bb33-ddba-44da-a329-5b38bf7cbd02

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_7a.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfParts
import Definitions.hex_8f.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopDensNonnegOfKappa
import Definitions.hex_c0.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SignedCoordinateEqSignSmul
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_cf.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfPartsC
import Theorems.hex_22.hex_68.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfNFZ
import Theorems.hex_79.hex_8b.Thm_Formalism_FourierDecayAlt_P_normal_form_actual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (hZS : NF.ActualZetaSmooth) (hAn : HerAnalyticCAll) : ThmPActual :=
  thmPActualOfNFZ Formalism.FourierDecayAlt.P.normal_form_actual hZS hAn
end Formalism.FourierDecayAlt.P5
