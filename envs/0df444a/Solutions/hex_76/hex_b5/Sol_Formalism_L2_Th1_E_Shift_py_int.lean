-- Prove2me | solution 1 for Formalism.L2.Th1.E.Shift.py_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:01:49.724144+00:00
-- url     : https://prove2.me/submissions/e9b1a30f-24dd-47ff-9ca9-592fbe78f012

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
import Theorems.hex_fc.hex_7a.Thm_Formalism_ELL_FormalGroupPointsSubgroup_y_int
import Theorems.hex_c5.hex_51.Thm_Formalism_ELL_TorsionIntegralEllipticTorsion_y_int
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Shift
variable {K : Type} [NormedField K] (W : WeierstrassCurve K)
namespace Formalism.L2.Th1.E.Shift
theorem _root_.solution [IsUltrametricDist K] (hW : Formalism.ELL.IntegralModel W) (R : W.toAffine.Point)
    (h : ‖px W R‖ ≤ 1) : ‖py W R‖ ≤ 1 := by
  cases R with
  | zero => simp [py]
  | some x y hxy => exact Formalism.ELL.TorsionIntegralEllipticTorsion.y_int W hW hxy.1 h
end Formalism.L2.Th1.E.Shift
