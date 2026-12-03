-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.res_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:58:01.605874+00:00
-- url     : https://prove2.me/submissions/6ad3108d-0307-40b6-b27b-838aa7457236

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_5d.hex_c7.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_congr
import Theorems.hex_5c.hex_bd.Thm_Formalism_MainNotions_G_CountingStatementReduction_RES_eval
import Theorems.hex_f0.hex_cc.Thm_Formalism_MainNotions_G_CountingStatementReduction_HB_low
import Theorems.hex_44.hex_32.Thm_Formalism_MainNotions_G_CountingStatementReduction_resEv_const
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (O : Type) [CommRing O] (r : ℕ) (c : ℤ) (ka : Fin (r + 1) → ℤ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) (hf : f ∈ HB O (r + 1) c ka) (m : Fin (r + 1) →₀ ℕ) :
    (evalG (R := O) (resMat O r) hM f).coeff m ∈ HB O r (ka 0) (fun i => ka i.succ) := by
  intro A _ _ b g u hg hbg hlow hdiag
  set φ := cAlg O A (Fin (r + 1)) with hφ
  set XX : Fin (r + 1) → MvPolynomial (Fin (r + 1)) A := fun j => X j with hXX
  have hmul : blk XX ((b * g).map φ) = lowM (((1 : (MvPolynomial (Fin (r + 1)) A)ˣ)) : MvPolynomial (Fin (r + 1)) A)
      (fun _ => 0) (b.map φ) * blk XX (g.map φ) := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [lowM_mul_blk_00]; simp
    · rw [lowM_mul_blk_0s]; simp
    · rw [lowerMatrix_mul_block_succ_zero]; simp
    · rw [lowM_mul_blk_ss, blk_ss, Matrix.map_mul]; simp
  have hu2 : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => blk XX (g.map φ) x.1 x.2)
      (genMat O (r + 1 + 1)).det) := by
    have := mapC_unit (O := O) (Fin (r + 1)) g hg
    rw [aeval_genMat_det] at this ⊢
    rw [blk_det]; exact this
  have hu1 : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => blk XX ((b * g).map φ) x.1 x.2)
      (genMat O (r + 1 + 1)).det) := by
    have := mapC_unit (O := O) (Fin (r + 1)) (b * g) hbg
    rw [aeval_genMat_det] at this ⊢
    rw [blk_det]; exact this
  have hu1' : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) =>
      (lowM (((1 : (MvPolynomial (Fin (r + 1)) A)ˣ)) : MvPolynomial (Fin (r + 1)) A) (fun _ => 0) (b.map φ) *
        blk XX (g.map φ)) x.1 x.2) (genMat O (r + 1 + 1)).det) := by
    rw [← hmul]; exact hu1
  let u' : Fin (r + 1) → (MvPolynomial (Fin (r + 1)) A)ˣ :=
    fun i => Units.map ((φ : A →+* MvPolynomial (Fin (r + 1)) A) : A →* MvPolynomial (Fin (r + 1)) A) (u i)
  have key := HB_low hf (1 : (MvPolynomial (Fin (r + 1)) A)ˣ) (fun _ => 0) (b.map φ) u'
    (fun i j hij => by rw [Matrix.map_apply, hlow i j hij, map_zero])
    (fun i => by rw [Matrix.map_apply, hdiag i]; rfl) XX (g.map φ) hu2 hu1'
  rw [← evalG_congr hmul hu1 hu1', ← RES_eval XX ((b * g).map φ) (mapC_unit _ (b * g) hbg) hM hu1,
    ← RES_eval XX (g.map φ) (mapC_unit _ g hg) hM hu2, resEv_const, resEv_const] at key
  have hchi : (((1 : (MvPolynomial (Fin (r + 1)) A)ˣ) ^ c * ∏ i, u' i ^ ka i : (MvPolynomial (Fin (r + 1)) A)ˣ) :
      MvPolynomial (Fin (r + 1)) A) = C ((chiB (ka 0) (fun i => ka i.succ) u : Aˣ) : A) := by
    have h1 : ((1 : (MvPolynomial (Fin (r + 1)) A)ˣ) ^ c * ∏ i, u' i ^ ka i) =
        Units.map ((φ : A →+* MvPolynomial (Fin (r + 1)) A) : A →* MvPolynomial (Fin (r + 1)) A)
          (chiB (ka 0) (fun i => ka i.succ) u) := by
      unfold chiB
      rw [one_zpow, one_mul, Fin.prod_univ_succ, map_mul, map_zpow, map_prod]
      simp only [map_zpow]
      rfl
    rw [h1]
    rfl
  rw [hchi] at key
  have := congrArg (fun P => coeff m P) key
  simp only [coeff_map, coeff_C_mul] at this
  exact this
end Formalism.MainNotions.G.CountingStatementReduction
