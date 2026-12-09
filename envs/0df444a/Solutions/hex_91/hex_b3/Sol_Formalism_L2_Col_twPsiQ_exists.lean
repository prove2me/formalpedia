-- Prove2me | solution 1 for Formalism.L2.Col.twPsiQ_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:16.285503+00:00
-- url     : https://prove2.me/submissions/8afe9231-6b57-42a1-a753-ca70e9ff28ad

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_d9.hex_3f.Thm_Formalism_L2_Col_twRes_exists
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}
variable {σ₀ : X.K →+* ℂ} {xi0 : X.E} {D : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : (qOf P).Prime) (hu : ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2) (hxi : IntAt P xi0) {a : X.E}
    (ha : IntAt P ((qOf P : X.E) ^ D * a)) : ∃ b : ℤ, IntAt P (xi0 * a - (b : X.E) / (qOf P : X.E) ^ D) := by
  have hq0 : (qOf P : X.E) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨b, hb⟩ := twRes_exists hq hu D _ (hxi.mul ha)
  refine ⟨b, ?_⟩
  have e : xi0 * a - (b : X.E) / (qOf P : X.E) ^ D = (xi0 * ((qOf P : X.E) ^ D * a) - b) / (qOf P : X.E) ^ D := by
    field_simp
  rw [e]
  exact hb
end Formalism.L2.Col
