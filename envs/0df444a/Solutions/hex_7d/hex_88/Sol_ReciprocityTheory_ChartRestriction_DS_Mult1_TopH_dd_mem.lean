-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.dd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:02:05.98148+00:00
-- url     : https://prove2.me/submissions/ac6f039b-e9cc-47db-9703-a423220f4721

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Theorems.hex_a1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_G
import Theorems.hex_c9.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_bound
import Theorems.hex_db.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_int_ind
import Theorems.hex_0a.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sigInt_integrable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_C_nonneg
import Theorems.hex_d7.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_KH_pos
import Theorems.hex_a9.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_inv_le
import Theorems.hex_29.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_mul_le
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul_inv
import Theorems.hex_e5.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_rpow_neg_le
import Theorems.hex_3c.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mul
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) (ha0 : 0 ≤ X.a) {φ : Mat k r → ℂ}
    (hφ : IsTestG φ) : sigInt D X φ X.w ∈ Vfl X := by
  obtain ⟨K, hK, M, hM0, R, hR0, hRK, hM⟩ := test_bound hφ
  have hint := sigInt_integrable D X hφ
  have hCw := C_nonneg X.dec
  refine ⟨M * X.Cw * (KH k r * R) ^ X.a * ∫ g : Mt k r, K.indicator (1 : Mat k r → ℝ) (Matrix.of g) ∂D.μG,
    fun x hx => ?_⟩
  have e1 : mc X (sigInt D X φ X.w) X.w x =
      ∫ g : Mt k r, ⟪X.w, X.σ x (φ (Matrix.of g) • X.σ (Matrix.of g) X.w)⟫_ℂ ∂D.μG := by
    unfold mc sigInt
    rw [← (X.σ x).integral_comp_comm hint, integral_inner ((X.σ x).integrable_comp hint)]
  rw [e1]
  have hb : ∀ᵐ g ∂D.μG, ‖⟪X.w, X.σ x (φ (Matrix.of g) • X.σ (Matrix.of g) X.w)⟫_ℂ‖ ≤
      (M * X.Cw * (KH k r * R) ^ X.a * gN x ^ (-X.a)) * K.indicator (1 : Mat k r → ℝ) (Matrix.of g) := by
    filter_upwards [ae_G D] with g hg
    rw [map_smul, inner_smul_right, norm_mul, ← ContinuousLinearMap.comp_apply, ← sig_mul X hx hg]
    by_cases hgK : Matrix.of g ∈ K
    · have hi : K.indicator (1 : Mat k r → ℝ) (Matrix.of g) = 1 := by simp [Set.indicator, hgK]
      have hφg : ‖φ (Matrix.of g)‖ ≤ M := by simpa [hi] using hM _ hg
      have h1 : gN x ≤ (KH k r * R) * gN (x * Matrix.of g) := by
        calc gN x = gN (x * Matrix.of g * (Matrix.of g)⁻¹) := by
              rw [Matrix.mul_assoc, gv_mul_inv hg, Matrix.mul_one]
          _ ≤ gN (x * Matrix.of g) * gN (Matrix.of g)⁻¹ := gN_mul_le _ _
          _ ≤ gN (x * Matrix.of g) * (KH k r * R) := by
              refine mul_le_mul_of_nonneg_left ((gN_inv_le hg).trans ?_) (gN_nonneg _)
              exact mul_le_mul_of_nonneg_left (hRK _ hgK) KH_pos.le
          _ = _ := mul_comm _ _
      have h2 : ‖⟪X.w, X.σ (x * Matrix.of g) X.w⟫_ℂ‖ ≤ X.Cw * ((KH k r * R) ^ X.a * gN x ^ (-X.a)) :=
        (X.dec _ (gv_mul hx hg)).trans (mul_le_mul_of_nonneg_left
          (rpow_neg_le (gN_pos hx) (mul_pos KH_pos ((gN_pos hg).trans_le (hRK _ hgK))) ha0 h1) hCw)
      rw [hi, mul_one]
      calc ‖φ (Matrix.of g)‖ * ‖⟪X.w, X.σ (x * Matrix.of g) X.w⟫_ℂ‖
          ≤ M * (X.Cw * ((KH k r * R) ^ X.a * gN x ^ (-X.a))) :=
            mul_le_mul hφg h2 (norm_nonneg _) hM0
        _ = _ := by ring
    · have hi : K.indicator (1 : Mat k r → ℝ) (Matrix.of g) = 0 := by simp [Set.indicator, hgK]
      have hφg : φ (Matrix.of g) = 0 := by
        have := hM _ hg; rw [hi, mul_zero] at this; exact norm_le_zero_iff.1 this
      rw [hi, hφg]; simp
  calc ‖∫ g : Mt k r, ⟪X.w, X.σ x (φ (Matrix.of g) • X.σ (Matrix.of g) X.w)⟫_ℂ ∂D.μG‖
      ≤ ∫ g : Mt k r, (M * X.Cw * (KH k r * R) ^ X.a * gN x ^ (-X.a)) *
          K.indicator (1 : Mat k r → ℝ) (Matrix.of g) ∂D.μG :=
        norm_integral_le_of_norm_le ((int_ind D hK).const_mul _) hb
    _ = _ := by rw [integral_const_mul]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
