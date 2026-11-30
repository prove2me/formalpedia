-- Prove2me | solution 1 for Formalism.L2.Th1.E.VAux.intS_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:08.409688+00:00
-- url     : https://prove2.me/submissions/ff3f025b-3efb-44f6-aa14-dad7047f3586

import Definitions.hex_0d.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementV
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_Th1_E_intRules
import Theorems.hex_44.hex_b4.Thm_Formalism_L2_Th1_E_substExpInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.VAux
namespace Formalism.L2.Th1.E.VAux
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {θ U : K⟦X⟧}
    (hθ0 : constantCoeff θ = 0) (hθ : IntS θ) (hU : IntS U) : IntS (U.subst θ) := by
  have hR := (intRules K).2.2.2.2.2.2.2.2.2
  have h := (substExpInt K Unit Unit (fun _ => θ) (fun _ => hθ0) (fun _ => (hR θ).1 hθ) 0 U
    (by simp) ((hR U).1 hU)).2.1
  exact (hR _).2 h
end Formalism.L2.Th1.E.VAux
