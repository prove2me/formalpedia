-- Prove2me | solution 1 for WlocSk.PtD.bInt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:49.104033+00:00
-- url     : https://prove2.me/submissions/893a26cd-c80a-4460-a555-8e631886d01e

import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Definitions.hex_69.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_PsiGenNorm
import Theorems.hex_45.hex_aa.Thm_WlocSk_PtD_psiGen_norm
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_d5.hex_9b.Thm_WlocSk_PtD_gr_mul
import Theorems.hex_51.hex_d2.Thm_WlocSk_PtD_gr_one
import Theorems.hex_f8.hex_e4.Thm_WlocSk_PtD_nilradical_half_sum_nonneg
import Theorems.hex_52.hex_67.Thm_WlocSk_PtD_opn_inv_le
import Theorems.hex_28.hex_a7.Thm_WlocSk_PtD_opn_le_mul_inv
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_5f.hex_2f.Thm_WlocSk_PtD_opn_pos
import Theorems.hex_ec.hex_06.Thm_WlocSk_PtD_sigma_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  {σ : Mat k r → (H →L[ℂ] H)} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace WlocSk.PtD
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (hσ : IsURepOn (Gr k r) σ)
    {w w' : H} {Cφ : ℝ} (hCφ : ∀ y ∈ Gr k r, ‖⟪w', σ y w⟫_ℂ‖ * opn y ^ N1H k r ≤ Cφ)
    {Kw : ℝ} (hKw0 : 0 ≤ Kw) (ξ : Vp) (p : Mt k r × Mt k r)
    (hh : Matrix.of p.1 ∈ Gr k r) (hhinv : opn (Matrix.of p.1)⁻¹ ≤ Kw)
    (hπ : ‖π (Matrix.of p.1)⁻¹ ξ‖ = ‖ξ‖) (hm : Matrix.of p.2 ∈ Gr k r)
    {g : Mat k r} (hg : g ∈ Gr k r) :
    ‖bInt z c σ π w' ξ (σ g w) p‖ ≤
      Cφ * (Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N1H k r * ‖ξ‖ *
        opn (Matrix.of p.2) ^ (-N1H k r) := by
  set h := Matrix.of p.1 with hdef
  set m := Matrix.of p.2 with mdef
  set N := N1H k r
  have hN : 0 ≤ N := nilradical_half_sum_nonneg
  have hmg : m * g ∈ Gr k r := gr_mul hm hg
  have hy : h * (m * g) ∈ Gr k r := gr_mul hh hmg
  have hhm : h * m ∈ Gr k r := gr_mul hh hm
  have hσeq : σ (h * m) (σ g w) = σ (h * (m * g)) w := by
    rw [← mul_assoc, sigma_mul hσ hhm hg]
  have hpsi : ‖star (psiGen k r z c m)‖ = 1 := by
    rw [norm_star]
    exact psiGen_norm z c m
  have hnorm : ‖bInt z c σ π w' ξ (σ g w) p‖ = ‖⟪w', σ (h * (m * g)) w⟫_ℂ‖ * ‖ξ‖ := by
    simp only [bInt]
    rw [norm_smul, norm_mul, hpsi, ← hdef, ← mdef, hσeq, hπ, mul_one]
  rw [hnorm]
  set y := h * (m * g)
  have hypos : 0 < opn y := opn_pos hy
  have hmpos : 0 < opn m := opn_pos hm
  have hCφ0 : 0 ≤ Cφ := le_trans (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (opn_nonneg _) _))
    (hCφ 1 gr_one)
  have hA : ‖⟪w', σ y w⟫_ℂ‖ ≤ Cφ * opn y ^ (-N) := by
    have h1 := hCφ y hy
    have hpow : 0 < opn y ^ N := Real.rpow_pos_of_pos hypos _
    rw [Real.rpow_neg (le_of_lt hypos), ← div_eq_mul_inv, le_div_iff₀ hpow]
    exact h1
  have hinvh : h⁻¹ * y = m * g := by
    simp only [y]
    rw [← mul_assoc, Matrix.nonsing_inv_mul h (gr_isUnit hh), one_mul]
  have hmle : opn m ≤ Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g) * opn y := by
    have e1 : opn m ≤ opn (m * g) * opn g⁻¹ := opn_le_mul_inv m hg
    have e2 : opn (m * g) ≤ opn h⁻¹ * opn y := by
      rw [← hinvh]
      exact opn_mul _ _
    have e3 : opn g⁻¹ ≤ opn (Hpk k r) * opn (Hpk k r) * opn g := opn_inv_le hg
    have e4 : opn h⁻¹ * opn y ≤ Kw * opn y := mul_le_mul_of_nonneg_right hhinv (le_of_lt hypos)
    calc opn m ≤ opn (m * g) * opn g⁻¹ := e1
      _ ≤ (Kw * opn y) * (opn (Hpk k r) * opn (Hpk k r) * opn g) := by
        apply mul_le_mul (e2.trans e4) e3 (opn_nonneg _)
        exact mul_nonneg hKw0 (le_of_lt hypos)
      _ = Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g) * opn y := by ring
  have hB0 : 0 ≤ Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g) :=
    mul_nonneg hKw0 (mul_nonneg (mul_nonneg (opn_nonneg _) (opn_nonneg _)) (opn_nonneg _))
  have hyN : opn y ^ (-N) ≤ (Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N * opn m ^ (-N) := by
    have hp : opn m ^ N ≤ (Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N * opn y ^ N := by
      rw [← Real.mul_rpow hB0 (le_of_lt hypos)]
      exact Real.rpow_le_rpow (le_of_lt hmpos) hmle hN
    have hmN : 0 < opn m ^ N := Real.rpow_pos_of_pos hmpos _
    have hyN' : 0 < opn y ^ N := Real.rpow_pos_of_pos hypos _
    rw [Real.rpow_neg (le_of_lt hypos), Real.rpow_neg (le_of_lt hmpos), ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀' hyN', mul_div_assoc', le_div_iff₀ hmN, one_mul]
    linarith [hp]
  calc ‖⟪w', σ y w⟫_ℂ‖ * ‖ξ‖ ≤ (Cφ * opn y ^ (-N)) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ ≤ (Cφ * ((Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N * opn m ^ (-N))) * ‖ξ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hyN hCφ0
    _ = Cφ * (Kw * (opn (Hpk k r) * opn (Hpk k r) * opn g)) ^ N * ‖ξ‖ * opn m ^ (-N) := by ring
end WlocSk.PtD
