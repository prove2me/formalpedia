-- Prove2me | solution 1 for GlobalTheory.HCXi.xiExists_of_besselXiIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:18:24.792599+00:00
-- url     : https://prove2.me/submissions/93907def-37df-41a7-bda0-1da0951879a6

import Mathlib
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_3e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionFunctionalEq
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HCXi
namespace GlobalTheory.HCXi
theorem _root_.solution : BesselXiIntegrable → Formalism.FourierDecayAlt.B.XiExists := fun h => h
end GlobalTheory.HCXi
