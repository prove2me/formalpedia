-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_transC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:02:37.04727+00:00
-- url     : https://prove2.me/submissions/93505a06-23d9-43bf-8c63-5750c06e76af

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_6c.hex_70.Thm_Formalism_IndefR_CxPass_BlockMetrics_inv_smul_ne
import Theorems.hex_77.hex_99.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_adj
import Theorems.hex_8c.hex_cf.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_pull
import Theorems.hex_c4.hex_ba.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_cm
import Theorems.hex_8e.hex_87.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_map_smul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (hq : QuotThrough) (σ : K →+* ℂ) {a ng nb dg db : ℕ} (H : Matrix (Fin a) (Fin a) K)
    (vg : Matrix (Fin a) (Fin ng) K) (vb : Matrix (Fin a) (Fin nb) K) (eb : Matrix (Fin a) (Fin a) K)
    (C : Matrix (Fin ng) (Fin nb) K) (D : Matrix (Fin nb) (Fin ng) K) (Hg : Matrix (Fin ng) (Fin ng) K)
    (Hb : Matrix (Fin nb) (Fin nb) K) (Pg : Matrix (Fin dg) (Fin ng) K) (Pb : Matrix (Fin db) (Fin nb) K)
    (N : Matrix (Fin dg) (Fin dg) K) (J : Matrix (Fin dg) (Fin db) K) (k : ℕ) (hk : 0 < k)
    (hHg : Hg = vgᴴ * H * vg) (hHb : Hb = (k : K)⁻¹ • (vbᴴ * H * vb))
    (hvg : ∀ i j, vg i j ∈ cmMax K) (hvb : ∀ i j, vb i j ∈ cmMax K)
    (heb : ∀ i j, eb i j ∈ cmMax K) (hpos : (Hg.map σ).PosDef) (hPg : Function.Surjective (Pg.map σ).mulVec)
    (hPb : Function.Surjective (Pb.map σ).mulVec) (hDC : D * C = 1) (hvC : vg * C = vb)
    (hvE : vg * (C * D) = eb * vg) (hadj : ebᴴ * H = H * eb) (hN : Pg * (C * D) = N * Pg)
    (hJ : Function.Injective J.mulVec) (hPC : Pg * C = J * Pb) :
    quotMetC (Pb.map σ) (Hb.map σ) =
      (((k : ℝ)⁻¹ : ℝ) : ℂ) • ((J.map σ)ᴴ * quotMetC (Pg.map σ) (Hg.map σ) * J.map σ) := by
  have hHgσ : Hg.map σ = (vg.map σ)ᴴ * H.map σ * vg.map σ := by
    rw [hHg, Matrix.map_mul, Matrix.map_mul, blk_cm σ vg hvg]
  have hDCσ : D.map σ * C.map σ = 1 := by
    rw [← Matrix.map_mul, hDC]
    simp [Matrix.map_one]
  have hT : vg.map σ * (C.map σ * D.map σ) = eb.map σ * vg.map σ := by
    simp only [← Matrix.map_mul, hvE]
  have hF : (eb.map σ)ᴴ * H.map σ = H.map σ * eb.map σ := by
    rw [← blk_cm σ eb heb]
    simp only [← Matrix.map_mul, hadj]
  have hEσ : (C.map σ * D.map σ)ᴴ * Hg.map σ = Hg.map σ * (C.map σ * D.map σ) := by
    rw [hHgσ]
    exact blk_adj (vg.map σ) (C.map σ * D.map σ) (C.map σ * D.map σ) (eb.map σ) (eb.map σ) (H.map σ) hT hT hF
  have hNσ : Pg.map σ * (C.map σ * D.map σ) = N.map σ * Pg.map σ := by
    simp only [← Matrix.map_mul, hN]
  have hPCσ : Pg.map σ * C.map σ = J.map σ * Pb.map σ := by
    simp only [← Matrix.map_mul, hPC]
  have hvCσ : vg.map σ * C.map σ = vb.map σ := by
    simp only [← Matrix.map_mul, hvC]
  have hJσ : Function.Injective (J.map σ).mulVec := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' J)
      (LinearMap.ker_eq_bot.mpr (fun a b hab => hJ (by simpa only [Matrix.toLin'_apply] using hab)))
    have hL : LinearMap.toMatrix' g * J = 1 := by
      rw [← LinearMap.toMatrix'_toLin' J, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    intro a b hab
    have h2 := congrArg (fun w => ((LinearMap.toMatrix' g).map σ) *ᵥ w) hab
    simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, hL] at h2
    simpa [Matrix.map_one] using h2
  have key := hq ng nb dg db (Hg.map σ) hpos (Pg.map σ) hPg (C.map σ) (D.map σ) hDCσ hEσ (N.map σ) hNσ
    (Pb.map σ) hPb (J.map σ) hJσ hPCσ
  have hc' : (((k : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp [hk.ne']
  have hHbσ : Hb.map σ = (((k : ℝ)⁻¹ : ℝ) : ℂ) • ((C.map σ)ᴴ * Hg.map σ * C.map σ) := by
    rw [hHb, blk_map_smul, Matrix.map_mul, Matrix.map_mul, blk_cm σ vb hvb, hHgσ,
      blk_pull (vg.map σ) (vb.map σ) (C.map σ) (H.map σ) hvCσ]
    congr 1
    simp [map_inv₀, map_natCast]
  unfold quotMetC
  rw [hHbσ, inv_smul_ne _ hc', Matrix.mul_smul, Matrix.smul_mul, inv_smul_ne _ (inv_ne_zero hc'), inv_inv]
  exact congrArg (fun M => (((k : ℝ)⁻¹ : ℝ) : ℂ) • M) key
end Formalism.IndefR.CxPass.BlockMetrics
