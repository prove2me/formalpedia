-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.gaugeExistsQQ_of_gCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:20.402318+00:00
-- url     : https://prove2.me/submissions/2e0332ec-019d-4101-8dda-7f2dcd8356e7

import Definitions.hex_d2.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQCore
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_37.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLam
import Definitions.hex_f8.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAdm
import Definitions.hex_f2.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBesselEigen
import Definitions.hex_4e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCutTr
import Definitions.hex_f8.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDGaugeQQAsm
import Theorems.hex_35.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_jdg_exists_of_gCore
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hK : Gauge.GCore) : GaugeExistsQQ := by
  refine ⟨0, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v
  exact jdg_exists_of_gCore hK 0 E Wp Wq S T f χ ν' m₀ top A₀ hB v
end Formalism.FourierDecayAlt.P.CutMP
