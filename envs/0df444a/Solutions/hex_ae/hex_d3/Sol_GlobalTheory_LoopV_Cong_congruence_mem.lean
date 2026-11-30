-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.congruence_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:17:13.530073+00:00
-- url     : https://prove2.me/submissions/f2b13150-d508-4d89-83d5-5c2fd3ad1804

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_LoopV_Cong_AllInt_mul
import Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_LoopV_Cong_mem_unimod
import Theorems.hex_4e.hex_17.Thm_GlobalTheory_LoopV_Cong_gramM_apply
import Theorems.hex_6d.hex_e7.Thm_GlobalTheory_LoopV_Cong_Dr1_eq
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_LoopV_Cong_gramM_det
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LoopV_Cong_main_gen
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_LoopV_Cong_Dr1_ne_zero
import Theorems.hex_d2.hex_4d.Thm_GlobalTheory_LoopV_Cong_frame_mem_of_XS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_13.hex_27.Thm_GlobalTheory_LoopC_Base_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' → ∃ I : Ideal (𝓞 D.host.E), I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ (∏ τ, ‖embS D τ (Gval (lf D F0) F')‖) ^ 4 * ∏ τ, ‖embS D τ (Dr1 (lf D F0) F')‖ ^ 2 ∧ ∀ a ∈ GlobalTheory.LoopV.stabU (ZhatL (lf D F0) F'), GlobalTheory.LoopV.EntIn I (a - 1) → ∃ n ∈ NLam Λ (lf D F0) ∩ NLam Λ F', ∀ c, n (frame F' c) = ∑ i, a i c • frame F' i := by
  intro D u u' F0 Λ hSt hBase hR F' hTF
  obtain ⟨hcard, hfinE, -, hm, -, hstar, hprod, -, -, -⟩ := GlobalTheory.real_places_facts D
  obtain ⟨hWH, -, hposW, -, -, -, -⟩ := GlobalTheory.LoopC.Base.main D u u' F0 Λ hSt hBase hR
  obtain ⟨-, ⟨-, hunim, hlift, -⟩, hXS⟩ := hR
  obtain ⟨⟨hlift', -, hG⟩, -, hXS'⟩ := hTF
  have hF : ∀ b, frame (lf D F0) b ∈ Λ := frame_mem_of_XS D Λ (lf D F0) hlift.1 hXS
  have hF' : ∀ b, frame F' b ∈ Λ := frame_mem_of_XS D Λ F' hlift'.1 hXS'
  have hf : 0 < D.R.f := by
    have h1 : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
    omega
  obtain ⟨τ0⟩ : Nonempty D.what₂.Tau := Fintype.card_pos_iff.mp (by rw [hcard]; exact hf)
  have hm0 : 0 < D.R.m := by omega
  have hW1 : Wsp D ⊔ Xsp (lf D F0) = orth (hS D) (Xplus (lf D F0)) := hWH.1
  have hpos : ∀ x ∈ orth (hS D) (Xplus (lf D F0)), x ∉ Xsp (lf D F0) →
      0 < (embS D τ0 ((hS D).hT x x)).re := by
    intro x hx hxX
    rw [← hW1] at hx
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    have hw2 : w ∈ LinearMap.range (D.sp.iXY 0) := hw
    obtain ⟨w', rfl⟩ := LinearMap.mem_range.mp hw2
    have hw'0 : w' ≠ 0 := by
      rintro rfl
      apply hxX
      simpa using hy
    have hyO : y ∈ orth (hS D) (Xplus (lf D F0)) := by rw [← hW1]; exact Submodule.mem_sup_right hy
    have hwO : D.sp.iXY 0 w' ∈ orth (hS D) (Xplus (lf D F0)) := by rw [← hW1]; exact Submodule.mem_sup_left hw
    have hyP : y ∈ Xplus (lf D F0) := Submodule.mem_sup_left hy
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hyO hwO
    have e1 : (hS D).hT y (D.sp.iXY 0 w') = 0 := hwO y hyP
    have e2 : (hS D).hT (D.sp.iXY 0 w') y = 0 := by rw [herm', e1, star_zero]
    have e3 : (hS D).hT y y = 0 := hyO y hyP
    have e4 : (hS D).hT (D.sp.iXY 0 w') (D.sp.iXY 0 w') = (D.sp.X 0).hT w' w' := D.sp.iXY_isom 0 hm0 w' w'
    simp only [map_add, LinearMap.add_apply]
    rw [e1, e2, e3, e4]
    simp only [map_zero, add_zero]
    exact hposW (embS D τ0) w' hw'0
  have hD : Dr1 (lf D F0) F' ≠ 0 := Dr1_ne_zero (lf D F0) F' (embS D τ0) (hstar τ0) hpos hG
  have hΛint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ ((hS D).hT y x) := fun x hx => (mem_unimod hunim x).1 hx
  have hΓint : AllInt (gramM (lf D F0) F') := fun p q => by
    rw [gramM_apply]
    rcases p with p | p <;> rcases q with q | q <;>
      exact hΛint _ (by first | exact hF q | exact hF' q) _ (by first | exact hF p | exact hF' p)
  have hGint : IsIntegral ℤ (Gval (lf D F0) F') := by
    have h1 : Gval (lf D F0) F' = (-1) ^ (D.R.rS + 1) * (gramM (lf D F0) F').det := by
      rw [gramM_det, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [h1]
    exact (isIntegral_one.neg.pow _).mul hΓint.det
  have hZint : AllInt (ZhatL (lf D F0) F') := fun i j => hΓint (Sum.inl i) (Sum.inr j)
  have hDint : IsIntegral ℤ (Dr1 (lf D F0) F') := by rw [Dr1_eq]; exact hZint.det
  obtain ⟨g, hg⟩ : ∃ g : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E g = Gval (lf D F0) F' := ⟨⟨_, hGint⟩, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E d = Dr1 (lf D F0) F' := ⟨⟨_, hDint⟩, rfl⟩
  have hg0 : g ≠ 0 := by rintro rfl; apply hG; rw [← hg, map_zero]
  have hd0 : d ≠ 0 := by rintro rfl; apply hD; rw [← hd, map_zero]
  refine ⟨Ideal.span {g ^ 2 * d}, ?_, le_of_eq ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (pow_ne_zero _ hg0) hd0
  · rw [Ideal.absNorm_span_singleton]
    have h1 := hprod (algebraMap (𝓞 D.host.E) D.host.E (g ^ 2 * d))
    rw [← Algebra.coe_norm_int] at h1
    have h2 : (((Algebra.norm ℤ (g ^ 2 * d)).natAbs : ℕ) : ℝ) = |(((Algebra.norm ℤ (g ^ 2 * d) : ℤ) : ℚ) : ℝ)| := by
      simp
    rw [h2, ← h1, map_mul, map_pow, hg, hd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
    ring
  · intro a ha hEnt
    have hent : ∀ i j, ∃ m : D.host.E, IsIntegral ℤ m ∧
        (a - 1) i j = (Gval (lf D F0) F' * Dr1 (lf D F0) F') * m := by
      intro i j
      obtain ⟨o, ho, hoe⟩ := hEnt i j
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp ho
      refine ⟨algebraMap (𝓞 D.host.E) D.host.E k * Gval (lf D F0) F', (RingOfIntegers.isIntegral_coe k).mul hGint, ?_⟩
      rw [← hoe]
      show algebraMap (𝓞 D.host.E) D.host.E (k * (g ^ 2 * d)) = _
      rw [map_mul, map_mul, map_pow, hg, hd]
      ring
    choose m hm hme using hent
    exact main_gen hunim (lf D F0) F' hF hF' hG hD (M := Matrix.of m) ha (fun i j => hm i j)
      (by ext i j; rw [hme, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul])
end GlobalTheory.LoopV.Cong
