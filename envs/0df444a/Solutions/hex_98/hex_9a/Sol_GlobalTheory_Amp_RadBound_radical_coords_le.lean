-- Prove2me | solution 1 for GlobalTheory.Amp.RadBound.radical_coords_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:41:37.409113+00:00
-- url     : https://prove2.me/submissions/4705c738-7823-4d71-89f8-c3f5707edc72

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RadicalCoordinatesBoundedMajorantLengths
import Theorems.hex_25.hex_e9.Thm_GlobalTheory_Amp_RadBound_eucl_comp_le
import Theorems.hex_bd.hex_58.Thm_GlobalTheory_Amp_RadBound_eucl_neg
import Theorems.hex_0b.hex_84.Thm_GlobalTheory_Amp_RadBound_eucl_sum_le
import Theorems.hex_63.hex_34.Thm_GlobalTheory_Amp_RadBound_inv_bound
import Theorems.hex_aa.hex_99.Thm_GlobalTheory_Amp_RadBound_isotropicLeviEmbedding_mulVec_dual_isotropic_coord
import Theorems.hex_e7.hex_bd.Thm_GlobalTheory_Amp_RadBound_col_comp
import Theorems.hex_c2.hex_f1.Thm_GlobalTheory_Amp_RadBound_Xst_eq
import Theorems.hex_9a.hex_be.Thm_GlobalTheory_Amp_RadBound_dr_eq
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_b3.hex_5d.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_inj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Amp_GramFlag_eucl_eq
import Theorems.hex_36.hex_58.Thm_GlobalTheory_Amp_GramFlag_gramSchmidt_lengths
import Theorems.hex_5c.hex_4c.Thm_GlobalTheory_Amp_LInv_lengths_basic
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_Amp_LInv_norm_le_eucl
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_Amp_NfMid_esI_inj
import Theorems.hex_f4.hex_d2.Thm_GlobalTheory_Amp_NfMid_herm_star
import Theorems.hex_6b.hex_89.Thm_GlobalTheory_Amp_NfMid_wI_inj
import Theorems.hex_35.hex_59.Thm_GlobalTheory_Amp_NfMid_zr_inv
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_Amp_Rad_esI_inj
import Theorems.hex_44.hex_7b.Thm_GlobalTheory_Amp_Rad_herm_star
import Theorems.hex_22.hex_70.Thm_GlobalTheory_Amp_Rad_mEmb_mem
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_d8.hex_a3.Thm_GlobalTheory_Amp_Rad_radical
import Theorems.hex_74.hex_08.Thm_GlobalTheory_Amp_Rad_skewM_skew
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_31.hex_f5.Thm_GlobalTheory_Amp_UEmb_esI_inj
import Theorems.hex_c0.hex_1b.Thm_GlobalTheory_Amp_UEmb_uEmb_esI
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Amp_UEmb_uEmb_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_Amp_UEmb_uEmb_mem
import Theorems.hex_d6.hex_1f.Thm_GlobalTheory_Amp_UEmb_upper_mem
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RadBound
open GlobalTheory.Amp.GramFlag (eucl_eq)
variable {k r : ℕ}
namespace GlobalTheory.Amp.RadBound
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (g₀ : Mat k r) (β : Fin r → ℕ) (De R₀ : ℝ), TwoFl k r z z' g₀ → IsNormal k r β g₀ → DeOK k r z z' g₀ De → 1 ≤ R₀ → ∀ m ∈ UH (Hb k), ∀ (y : UToff β → ℂ) (q : PPar k r) (a : Fin r → ℝ), (∀ b, 0 < a b) → Sg k r z' (uEmb k r (upperOff β y) * pOf k r q * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m) ≤ R₀ → Sg k r z (g₀ * (uEmb k r (upperOff β y) * pOf k r q * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)) ≤ R₀ → (∀ b, eucl (m⁻¹ *ᵥ q.1 b) ≤ r * R₀ ^ (2 * r - 1) * De) ∧ (∀ p, ‖q.2.1 p‖ ≤ r * R₀ ^ (4 * r - 2) * De ^ 2) ∧ ∀ b, |q.2.2 b| ≤ r * R₀ ^ (4 * r - 2) * De ^ 2 := by
  intro k r z z' g₀ β De R₀ hTF hNorm hDeOK hR₀ m hm y q a ha hSz' hSz
  classical
  have UH_mul : ∀ {g h : Mat k r}, g ∈ UH (Hpk k r) → h ∈ UH (Hpk k r) → g * h ∈ UH (Hpk k r) := by
    intro g h hg hh
    simp only [UH, Set.mem_setOf_eq] at hg hh ⊢
    rw [Matrix.conjTranspose_mul,
      show hᴴ * gᴴ * Hpk k r * (g * h) = hᴴ * (gᴴ * Hpk k r * g) * h by simp only [Matrix.mul_assoc],
      hg, hh]
  have uEmb_Xst : ∀ (V : Matrix (Fin r) (Fin r) ℂ) {w : Fin (2 * r + k + 1) → ℂ},
      w ∈ Xst k r → uEmb k r V *ᵥ w ∈ Xst k r := by
    intro V w hw
    rw [Xst_eq hw, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [Matrix.mulVec_smul, UEmb.uEmb_esI]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨a, rfl⟩
  have skew_le : ∀ (S K : Matrix (Fin r) (Fin r) ℂ), (∀ c d, star (S d c) = -S c d) →
      (∀ c d, star (K d c) = K c d) → ∀ T : ℝ, (∀ c d, ‖S c d + K c d‖ ≤ T) →
      ∀ c d, ‖S c d‖ ≤ T := by
    intro S K hS hK T h c d
    have e : S c d = ((S c d + K c d) - star (S d c + K d c)) / 2 := by
      rw [star_add, hS, hK]
      ring
    have h1 := norm_sub_le (S c d + K c d) (star (S d c + K d c))
    rw [norm_star] at h1
    rw [e, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [h c d, h d c]
  obtain ⟨hzW, hz'W, -, -, hg₀, -, hDr⟩ := hTF
  obtain ⟨x, hxdef⟩ : ∃ x, x = uEmb k r (upperOff β y) * pOf k r q *
      uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = pEl k r q.1 (skewM q.2.1 q.2.2) *
      uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m := ⟨_, rfl⟩
  rw [← hxdef] at hSz' hSz
  have hR0 : 0 ≤ R₀ := by linarith
  have hDe0 : 0 ≤ De := by linarith [hDeOK.1]
  have ha0 : ∀ b, (a b : ℂ) ≠ 0 := fun b => by exact_mod_cast (ha b).ne'
  have hDu : IsUnit (Matrix.diagonal fun b => (a b : ℂ)).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => ha0 b)
  have hUdet : (upperOff β y).det = 1 := UEmb.det_upper _
  have hUu : IsUnit (upperOff β y).det := by rw [hUdet]; exact isUnit_one
  have hSskew : (skewM q.2.1 q.2.2)ᴴ = -skewM q.2.1 q.2.2 := Rad.skewM_skew _ _
  have hUN : uEmb k r (upperOff β y) ∈ Nset k r := UEmb.upper_mem _
  have hPN : pEl k r q.1 (skewM q.2.1 q.2.2) ∈ Nset k r :=
    (((Rad.radical k r).1 q.1 (skewM q.2.1 q.2.2)).2.2.2 hSskew).1
  have hDG : uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) ∈ GG k r := UEmb.uEmb_mem _ hDu
  have hMG : mEmb k r m ∈ GG k r := Rad.mEmb_mem m hm
  have hDMG := UH_mul hDG hMG
  have hQG : Q ∈ GG k r := by rw [hQ]; exact UH_mul (UH_mul hPN.1 hDG) hMG
  have hxQ : x = uEmb k r (upperOff β y) * Q := by
    rw [hxdef, hQ, pOf]
    simp only [Matrix.mul_assoc]
  have hxG : x ∈ GG k r := by rw [hxQ]; exact UH_mul hUN.1 hQG
  have hx'G : g₀ * x ∈ GG k r := UH_mul hg₀ hxG
  have h1UW : ∀ w : Fin (2 * r + k + 1) → ℂ, (1 : Mat k r) ∈ UWset k r w := by
    intro w
    simp [UWset, UH]
  have hSset : ∀ w, ∀ n ∈ Nset k r, n ∈ Sset k r w :=
    fun w n hn => ⟨1, h1UW w, n, hn, (one_mul n).symm⟩
  have h1K : (1 : Mat k r) ∈
      (GG k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat k r))) :=
    ⟨by simp [UH], Submonoid.one_mem _⟩
  have LB' := LInv.lengths_basic k r z' hz'W
  have LB := LInv.lengths_basic k r z hzW
  have hal : ∀ b, (a b)⁻¹ ≤ R₀ := by
    intro b
    have e1 := (LB'.1 Q hQG _ (hSset z' _ hUN) 1 h1K).1 b.castSucc
    have e2 := (LB'.1 _ hDMG _ (hSset z' _ hPN) 1 h1K).1 b.castSucc
    have e3 := LB'.2.1 a ha m hm b
    have hQ' : Q = pEl k r q.1 (skewM q.2.1 q.2.2) *
        (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m) * 1 := by
      rw [hQ, Matrix.mul_one, Matrix.mul_assoc]
    calc (a b)⁻¹ = lA k r z' x b.castSucc := by
          rw [hxQ, ← Matrix.mul_one (uEmb k r (upperOff β y) * Q), e1, hQ', e2, e3]
      _ ≤ Sg k r z' x := ((LB'.2.2 x).2.1 _).2
      _ ≤ R₀ := hSz'
  obtain ⟨u', hu'len, -⟩ := GramFlag.gramSchmidt_lengths k r z (g₀ * x) hx'G
  have hWb : ∀ a', eucl (∑ b, upper u' b a' • ((g₀ * x)⁻¹ *ᵥ bvec (eI k r b))) ≤ R₀ := by
    intro a'
    rw [(hu'len a').1]
    exact ((LB.2.2 (g₀ * x)).2.1 _).2.trans hSz
  obtain ⟨Mm, hMm⟩ : ∃ Mm : Matrix (Fin r) (Fin r) ℂ, Mm = (upperOff β y)ᴴ * Zr k r g₀⁻¹ :=
    ⟨_, rfl⟩
  have hM : ∀ b, (g₀ * x)⁻¹ *ᵥ bvec (eI k r b) = ∑ d, Mm d b • (Q⁻¹ *ᵥ bvec (esI k r d)) := by
    intro b
    have hyX : uEmb k r (upperOff β y)⁻¹ *ᵥ (g₀⁻¹ *ᵥ bvec (eI k r b)) ∈ Xst k r :=
      uEmb_Xst _ (hNorm.2.1 b).1
    rw [hxQ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, UEmb.uEmb_inv _ hUu, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Xst_eq hyX, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mulVec_smul]
    congr 1
    rw [isotropicLeviEmbedding_mulVec_dual_isotropic_coord, Matrix.nonsing_inv_nonsing_inv _ hUu, hMm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_apply, Rad.mulVec_bvec]
    rfl
  obtain ⟨Nm, hNm⟩ : ∃ Nm : Matrix (Fin r) (Fin r) ℂ, Nm = Mm * upper u' := ⟨_, rfl⟩
  have hW' : ∀ a', (∑ b, upper u' b a' • ((g₀ * x)⁻¹ *ᵥ bvec (eI k r b))) =
      ∑ d, Nm d a' • (Q⁻¹ *ᵥ bvec (esI k r d)) := by
    intro a'
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_smul, hNm, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hWb' : ∀ a', eucl (∑ d, Nm d a' • (Q⁻¹ *ᵥ bvec (esI k r d))) ≤ R₀ := by
    intro a'
    rw [← hW' a']
    exact hWb a'
  have hcol := fun d => col_comp q.1 (skewM q.2.1 q.2.2) a ha m hm d
  simp only [← hQ] at hcol
  have hcol1 : ∀ d c, (Q⁻¹ *ᵥ bvec (esI k r d)) (esI k r c) = if c = d then (a c : ℂ) else 0 :=
    fun d => (hcol d).1
  have hNcol : ∀ a', eucl (fun c => (a c : ℂ) * Nm c a') ≤ R₀ := by
    intro a'
    have e : (fun c => (a c : ℂ) * Nm c a') =
        fun c => (∑ d, Nm d a' • (Q⁻¹ *ᵥ bvec (esI k r d))) (esI k r c) := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol1]
      simp [mul_comm]
    rw [e]
    exact (eucl_comp_le (esI k r) (fun c c' h => (Rad.esI_inj c c').1 h) _).trans (hWb' a')
  have hZr : Zr k r g₀⁻¹ = (Zr k r g₀)ᴴ := NfMid.zr_inv hg₀
  have hdr := dr_eq z z' g₀
  have hZne : ‖(Zr k r g₀).det‖ ≠ 0 := by rw [← hdr]; exact hDr
  have hZDe : ‖(Zr k r g₀).det‖⁻¹ ≤ De := by
    rw [← hdr]
    exact hDeOK.2 ⟨r, by omega⟩ le_rfl (by rw [hdr]; exact norm_ne_zero_iff.1 hZne)
  have hdetN : ‖Nm.det‖ = ‖(Zr k r g₀).det‖ := by
    rw [hNm, Matrix.det_mul, hMm, Matrix.det_mul, hZr, Matrix.det_conjTranspose,
      Matrix.det_conjTranspose, hUdet, UEmb.det_upper]
    simp
  have hNdet : Nm.det ≠ 0 := by
    intro h
    apply hZne
    rw [← hdetN, h, norm_zero]
  have hNDe : ‖Nm.det‖⁻¹ ≤ De := by rw [hdetN]; exact hZDe
  obtain ⟨hinvE, hac⟩ := inv_bound Nm a ha R₀ De hR₀ hal hNcol hNdet hNDe
  have hNu : Nm * Nm⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hNdet)
  have hErep : ∀ d, Q⁻¹ *ᵥ bvec (esI k r d) =
      ∑ a', Nm⁻¹ a' d • ∑ d', Nm d' a' • (Q⁻¹ *ᵥ bvec (esI k r d')) := by
    intro d
    funext i
    have hone := fun d' => congrFun (congrFun hNu d') d
    simp only [Matrix.mul_apply] at hone
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (Q⁻¹ *ᵥ bvec (esI k r d)) i
        = ∑ d', (1 : Matrix (Fin r) (Fin r) ℂ) d' d * (Q⁻¹ *ᵥ bvec (esI k r d')) i := by
          simp [Matrix.one_apply]
      _ = _ := by
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [← hone d', Finset.sum_mul]
          exact Finset.sum_congr rfl fun a' _ => by ring
  have hEbd : ∀ d, eucl (Q⁻¹ *ᵥ bvec (esI k r d)) ≤ r * R₀ ^ (2 * r - 1) * De := by
    intro d
    have hr : 1 ≤ r := by have := d.isLt; omega
    rw [hErep d]
    refine (eucl_sum_le (fun a' => Nm⁻¹ a' d) _ (R₀ ^ (2 * r - 2) * De) R₀
      (fun a' => hinvE a' d) hWb').trans (le_of_eq ?_)
    have e : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    rw [e, pow_succ]
    ring
  have hSK : ∀ c d, ‖skewM q.2.1 q.2.2 c d + herm (Hb k) (q.1 d) (q.1 c) / 2‖ ≤
      r * R₀ ^ (4 * r - 2) * De ^ 2 := by
    intro c d
    have hr : 1 ≤ r := by have := d.isLt; omega
    have e1 := (hcol d).2.2 c
    have e2 : skewM q.2.1 q.2.2 c d + herm (Hb k) (q.1 d) (q.1 c) / 2 =
        -((a c : ℂ) * (Q⁻¹ *ᵥ bvec (esI k r d)) (eI k r c)) := by
      rw [e1, ← mul_assoc, mul_inv_cancel₀ (ha0 c), one_mul]
      ring
    rw [e2, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha c)]
    calc a c * ‖(Q⁻¹ *ᵥ bvec (esI k r d)) (eI k r c)‖
        ≤ (R₀ ^ (2 * r - 1) * De) * (r * R₀ ^ (2 * r - 1) * De) :=
          mul_le_mul (hac c) ((LInv.norm_le_eucl _ _).trans (hEbd d)) (norm_nonneg _)
            (mul_nonneg (pow_nonneg hR0 _) hDe0)
      _ = r * R₀ ^ (4 * r - 2) * De ^ 2 := by
          have e : 4 * r - 2 = (2 * r - 1) + (2 * r - 1) := by omega
          rw [e, pow_add]
          ring
  have hskew : ∀ c d : Fin r, ‖skewM q.2.1 q.2.2 c d‖ ≤ r * R₀ ^ (4 * r - 2) * De ^ 2 := by
    intro c d
    refine skew_le (skewM q.2.1 q.2.2) (Matrix.of fun c d => herm (Hb k) (q.1 d) (q.1 c) / 2)
      (fun c d => ?_) (fun c d => ?_) _ (fun c d => ?_) c d
    · have := congrFun (congrFun hSskew c) d
      simpa [Matrix.conjTranspose_apply] using this
    · simp only [Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, star_mul', Rad.herm_star]
      simp
    · simpa only [Matrix.of_apply] using hSK c d
  refine ⟨fun b => ?_, fun p => ?_, fun b => ?_⟩
  · have e : m⁻¹ *ᵥ q.1 b = -(fun j => (Q⁻¹ *ᵥ bvec (esI k r b)) (wI k r j)) := by
      funext j
      simp only [Pi.neg_apply, (hcol b).2.1 j, neg_neg]
    rw [e, eucl_neg]
    exact (eucl_comp_le (wI k r) (fun j j' h => (Rad.wI_inj j j').1 h) _).trans (hEbd b)
  · have e : q.2.1 p = skewM q.2.1 q.2.2 p.1.1 p.1.2 := by
      simp only [skewM, dif_pos p.2]
    rw [e]
    exact hskew _ _
  · have e : skewM q.2.1 q.2.2 b b = (q.2.2 b : ℂ) * Complex.I := by
      simp [skewM]
    have := hskew b b
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
end GlobalTheory.Amp.RadBound
