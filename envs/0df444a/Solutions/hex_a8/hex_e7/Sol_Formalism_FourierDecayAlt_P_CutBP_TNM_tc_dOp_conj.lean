-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.tc_dOp_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:55:15.920574+00:00
-- url     : https://prove2.me/submissions/34f8ad59-2670-4bd1-ab46-98c4222db99b

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a1.hex_57.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_exp_swap
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_2e.hex_86.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uh_inv
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_0d.hex_14.Thm_Formalism_FourierDecayAlt_P_QrD_dOp_hasDeriv
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_21.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_inv
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_56.hex_bb.Thm_P2M_PI_MirrorSection__uh_inv_11c75eae1df9
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
theorem _root_.solution (hπ : IsCRepOn (UWset k r z) π) (hc : ContinuousOn π (UWset k r z)) {g : B.Mat k r}
    (hg : g ∈ UWset k r z) {X : B.Mat k r} (hX : P.QrD.InLieW k r z X)
    (hY : P.QrD.InLieW k r z (g * X * g⁻¹)) :
    (P.QrD.dOp π (g * X * g⁻¹)).comp (π g) = (π g).comp (P.QrD.dOp π X) := by
  have hiU := WeylGroupFacts.uh_inv hg.1
  have ug := WeylGroupFacts.isUnit_of_uh hg.1
  have key : ∀ t : ℝ, (π (NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹)))).comp (π g) =
      (π g).comp (π (NormedSpace.exp ((t : ℂ) • X))) := by
    intro t
    have hE := P.QrD.exp_uw hX t
    have hE' := P.QrD.exp_uw hY t
    have hconj : NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹)) * g = g * NormedSpace.exp ((t : ℂ) • X) := by
      have h := P.LeftDerivativeCurves.exp_swap hiU X t
      rw [Matrix.nonsing_inv_nonsing_inv _ ug] at h
      calc NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹)) * g
          = g * (g⁻¹ * NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹))) * g := by
            rw [← Matrix.mul_assoc g, Matrix.mul_nonsing_inv _ ug, Matrix.one_mul]
        _ = g * (NormedSpace.exp ((t : ℂ) • X) * g⁻¹) * g := by rw [h]
        _ = g * NormedSpace.exp ((t : ℂ) • X) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ug, Matrix.mul_one]
    rw [← hπ.2 _ hE' _ hg, ← hπ.2 _ hg _ hE, hconj]
  have hd1 := P.QrD.dOp_hasDeriv hπ hc hX
  have hd2 := P.QrD.dOp_hasDeriv hπ hc hY
  let L1 : (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) := ContinuousLinearMap.compL ℂ W W W (π g)
  let L2 : (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) := (ContinuousLinearMap.compL ℂ W W W).flip (π g)
  have h1 := (L1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd1
  have h2 := (L2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd2
  have hfun : ((L2.restrictScalars ℝ) ∘ fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • (g * X * g⁻¹)))) =
      ((L1.restrictScalars ℝ) ∘ fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • X))) := by
    funext t
    exact key t
  rw [hfun] at h2
  exact h2.unique h1
end Formalism.FourierDecayAlt.P.CutBP.TNM
