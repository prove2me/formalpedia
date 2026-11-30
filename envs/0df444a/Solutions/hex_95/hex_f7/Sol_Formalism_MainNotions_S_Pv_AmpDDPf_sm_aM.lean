-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.sm_aM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:48:37.701306+00:00
-- url     : https://prove2.me/submissions/bd42b4cc-66fe-40ca-9dd9-efe0e263ef34

import Definitions.hex_ec.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NormPsiOne
import Definitions.hex_6d.hex_92.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_MeasurableMulInvInv
import Theorems.hex_04.hex_cf.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_meas_cM
import Theorems.hex_e9.hex_79.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sm_piV
import Theorems.hex_03.hex_dc.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_measurable_mul_inv_inv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a4.hex_e0.Thm_Formalism_FourierDecayAlt_P_G7_continuous_psi
import Theorems.hex_0b.hex_99.Thm_Formalism_FourierDecayAlt_P_S3dx6_continuous_psi
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_82.hex_87.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_psi
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_9f.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_smul_2b8e29e4d5bc
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD
variable {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp]
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution [FiniteDimensional ℂ Wp] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ}
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)}
    (hT : 0 < Tz k r z) (hπ : PI.UpqRep.IsHCTypeW k r z u π) (c : ℂ) (w0 v : H) (ξ : Wp)
    {α : Type*} [MeasurableSpace α] {t : α → Mt k r} {p1 : α → Mt k r × Mt k r} (ht : Measurable t)
    (hp1 : Measurable p1) :
    StronglyMeasurable fun a => aM z c π σ w0 v ξ (t a) (p1 a) := by
  have hps : Measurable fun a => psi k r z c (Matrix.of (p1 a).2) :=
    (Formalism.FourierDecayAlt.P.S3dx6.continuous_psi z c).measurable.comp (measurable_snd.comp hp1)
  have hc : Measurable fun a => cM σ v w0 (Formalism.FourierDecayAlt.P.B7.mulM (Formalism.FourierDecayAlt.P.B7.mulM
      (Formalism.FourierDecayAlt.P.B7.invM (p1 a).1) (Formalism.FourierDecayAlt.P.B7.invM (p1 a).2)) (t a)) :=
    (meas_cM hσ v w0).comp (measurable_mul_inv_inv (measurable_fst.comp hp1) (measurable_snd.comp hp1) ht)
  exact (hps.mul hc).stronglyMeasurable.smul ((sm_piV hT hπ ξ).comp_measurable (measurable_fst.comp hp1))
end Formalism.MainNotions.S.Pv.AmpDDPf
