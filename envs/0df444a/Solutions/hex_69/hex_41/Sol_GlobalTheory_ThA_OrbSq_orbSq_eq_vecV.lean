-- Prove2me | solution 1 for GlobalTheory.ThA.OrbSq.orbSq_eq_vecV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:01.935158+00:00
-- url     : https://prove2.me/submissions/7277b107-f213-42f8-9527-c86a254e0a31

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Theorems.hex_78.hex_34.Thm_GlobalTheory_ThA_OrbSq_ptMat_sw
import Theorems.hex_c3.hex_57.Thm_GlobalTheory_ThA_OrbSq_ptG_sw
import Theorems.hex_e2.hex_88.Thm_GlobalTheory_ThA_OrbSq_rootMeas_iff
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_ThA_OrbSq_hsNormSq_hsVec
import Theorems.hex_08.hex_d3.Thm_GlobalTheory_ThA_OrbSq_haar_smul
import Theorems.hex_fd.hex_a8.Thm_GlobalTheory_ThA_OrbSq_orbInt_eq
import Theorems.hex_3b.hex_20.Thm_GlobalTheory_ThA_OrbSq_hs_orbJ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_6e.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx3_d_orbJConv
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2b.hex_e0.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_haar_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_70.hex_f2.Thm_Formalism_FourierDecayAlt_P_exists_isotropic_frame
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_49.hex_8e.Thm_Formalism_FourierDecayAlt_P_radial_measure_is_haar
import Theorems.hex_6d.hex_73.Thm_Formalism_FourierDecayAlt_P_relevant_points_holds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_ThA_QuotCut_isOrbQuot_withDensity
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
namespace GlobalTheory.ThA.OrbSq
theorem _root_.solution : ∃ c₃ : ℝ, ∀ (k r : ℕ) (L : LocBessel k r) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (Bs : B.RealPlaceData k r L.Wp L.Wq) (cN A : ℝ) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (F : B.Mat k r → (L.Wq →L[ℂ] L.Wp)), IsStdOf L μsec Bs → IsRatioN k r cN → L.c = cStd → L.κN ≠ 0 → L.κN ≠ ⊤ → D.IsBaseFrame Bs ν' m₀ → c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ A → B.InCC A 1 F → ∀ γ : Point ℂ (r + 1), 0 < ThB.Gpt (Tz k r L.z) (Tz k r L.z') γ → ThB.orbSq L F γ = ENNReal.ofReal ((L.κN.toReal * cN) ^ 4 * (Real.pi ^ (rootPat γ).card) ^ 2 * ‖B.hsVec (D.vecV Bs ν' m₀ F (γ.1.map fun b => (b.2, b.1)))‖ ^ 2) := by
  obtain ⟨c₃, hconv⟩ := Dx3.d_orbJConv
  refine ⟨c₃, ?_⟩
  intro k r L μsec Bs cN A ν' m₀ F hS hN hc _ hκ hb hA hF γ hγ
  have hz : Bs.z = L.z := hS.1
  have hz' : Bs.z' = L.z' := hS.2.1
  have hp := isLocPt_sw γ
  have hG : 0 < D.ptG (Tz k r Bs.z * Tz k r Bs.z') r (sw γ.1) := by rw [hz, hz', ptG_sw]; exact hγ
  have hFc : ContinuousOn F (B.GV k r) := by
    obtain ⟨c, hc⟩ := hF
    exact B5.ckOn_continuousOn hc.1
  obtain ⟨hw, hd⟩ := VV.ptMatN_monoP' (sw γ.1) (r + 1) hp.2 hp.1
  have hπ : 0 < Real.pi ^ (rootPat γ).card := by positivity
  have facts : ∀ g ∈ B.GV k r, Zhat k r Bs.z Bs.z' g = D.ptMatN (sw γ.1) (r + 1) →
      0 < Gf k r Bs.z Bs.z' g ∧ C6.IsRelevant Bs g ∧ B.IsHaarOn (C6.Rset g) (D.muR Bs g (permOf γ)) ∧
      ∃ θ, D.IsNormCut Bs g (D.muR Bs g (permOf γ)) θ ∧
        Integrable (fun p => θ p • D.orbIntegrand Bs g F p) Bs.μSS := by
    intro g hg hZ
    have hpos : 0 < Gf k r Bs.z Bs.z' g := by
      rw [← ptG_spec k r Bs.z Bs.z' _ _ hp hZ]; exact hG
    have hrel := relevant_points_holds k r _ _ Bs _ g hp hg hZ
    exact ⟨hpos, hrel, radial_measure_is_haar k r _ _ Bs g _ _ hg hd (hZ.trans hw),
      hconv k r _ _ Bs g _ _ A F hg hrel hd (hZ.trans hw) hpos hA hF⟩
  have val : ∀ g μR ν, IsPtRep L γ g ∧ IsRelStab L g ∧ IsRootMeas L γ g μR ∧ IsOrbQuot L g μR ν →
      hsNormSq (OrbInt L F g ν) = (L.κN.toReal * cN) ^ 4 * (Real.pi ^ (rootPat γ).card) ^ 2 *
        ‖B.hsVec (D.vecV Bs ν' m₀ F (γ.1.map fun b => (b.2, b.1)))‖ ^ 2 := by
    rintro g μR ν ⟨⟨hg, hZ⟩, -, hR, hQ⟩
    rw [← hz, ← hz', ← ptMat_sw] at hZ
    obtain ⟨hpos, hrel, hH, hex⟩ := facts g hg hZ
    rw [(rootMeas_iff L Bs hz hc γ hg hZ hpos μR).1 hR, inv_pow] at hQ
    rw [orbInt_eq L Bs hS hc hN hFc hrel hH hπ hQ hex.choose_spec.1, ← hs_orbJ L Bs hb F _ hp hG hg hZ]
    unfold D.orbJ
    rw [dif_pos hex, hsNormSq_hsVec]
    generalize (∫ p, hex.choose p • D.orbIntegrand Bs g F p ∂Bs.μSS) = X
    have e : ∀ t : ℝ, B.hsVec (t • X) = t • B.hsVec X := fun _ => rfl
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  apply le_antisymm
  · unfold ThB.orbSq
    refine iSup_le fun g => iSup_le fun μR => iSup_le fun ν => iSup_le fun h => ?_
    rw [val g μR ν h]
  · obtain ⟨g, hg, hZ, -⟩ := exists_isotropic_frame k r _ _ Bs ν' m₀ _ hb hp hG
    obtain ⟨hpos, hrel, hH, θ, hθ, -⟩ := facts g hg hZ
    have ha0 : ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) ≠ 0 := by
      have : 0 < Real.pi⁻¹ ^ (rootPat γ).card := by positivity
      simpa using this
    have hQ := GlobalTheory.ThA.QuotCut.isOrbQuot_withDensity k r L g (ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) • D.muR Bs g (permOf γ))
      (fun p => Real.pi ^ (rootPat γ).card * θ p) cN hN hκ hg (haar_smul hH ha0 ENNReal.ofReal_ne_top)
      (hθ.1.const_mul _) (fun p => mul_nonneg hπ.le (hθ.2.1 p)) (by
        intro p h1 h2 h3 h4
        have h5 : ∫ a, θ (stabAct g (Matrix.of a) p) ∂(D.muR Bs g (permOf γ)) = 1 :=
          hθ.2.2 p ⟨by rw [hz]; exact h3, h1, by rw [hz']; exact h4, h2⟩
        rw [integral_smul_measure, integral_const_mul, h5, ENNReal.toReal_ofReal (by positivity), inv_pow,
          smul_eq_mul, mul_one, inv_mul_cancel₀ hπ.ne'])
    have hadm : IsPtRep L γ g ∧ IsRelStab L g ∧ IsRootMeas L γ g _ ∧ IsOrbQuot L g _ _ :=
      ⟨⟨hg, by rw [← hz, ← hz', ← ptMat_sw]; exact hZ⟩,
        fun a ha => by rw [hc, ← hz, ← hz']; exact hrel.2 a ha,
        (rootMeas_iff L Bs hz hc γ hg hZ hpos _).2 rfl, hQ⟩
    rw [← val _ _ _ hadm]
    unfold ThB.orbSq
    exact le_iSup_of_le g (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hadm le_rfl)))
end GlobalTheory.ThA.OrbSq
