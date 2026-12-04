-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_genTransfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:40:16.180636+00:00
-- url     : https://prove2.me/submissions/9d561d90-831d-4de3-8307-4a4b36b61e8d

import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Definitions.hex_2c.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyTr
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Definitions.hex_17.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCFinal
import Definitions.hex_c2.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTop
import Theorems.hex_f2.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gCore_of_genTransfer
import Theorems.hex_03.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutMP_energy_reality_holds
import Theorems.hex_45.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_energy_trace_identity_holds
import Theorems.hex_f1.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_openQQ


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
theorem _root_.solution (hJ : JfSmoothDS) (hG : Gauge.GC.GenTransfer)
    (hD : JDecayTrQQ) (hA : JAdjTrQQ) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_openQQ hJ (Gauge.GC.gCore_of_genTransfer hG) energy_trace_identity_holds energy_reality_holds hD hA
end Formalism.FourierDecayAlt.P.CutMP
