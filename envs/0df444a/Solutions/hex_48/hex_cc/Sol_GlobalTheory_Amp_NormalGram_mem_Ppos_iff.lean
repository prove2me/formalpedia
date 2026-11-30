-- Prove2me | solution 1 for GlobalTheory.Amp.NormalGram.mem_Ppos_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:48.039999+00:00
-- url     : https://prove2.me/submissions/19dc4232-cd9c-4666-af9c-b042e6f4eab4

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalForm
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_Amp_NormalGram_idx_cases
import Theorems.hex_8e.hex_b5.Thm_GlobalTheory_Amp_NormalGram_H_eI
import Theorems.hex_6f.hex_cc.Thm_GlobalTheory_Amp_NormalGram_H_esI
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_Amp_NormalGram_H_wI
import Theorems.hex_f0.hex_2e.Thm_GlobalTheory_Amp_NormalGram_herm_eI
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_Amp_NormalGram_herm_mid
import Theorems.hex_01.hex_93.Thm_GlobalTheory_Amp_NormalGram_mid_uEmb
import Theorems.hex_14.hex_ea.Thm_GlobalTheory_Amp_NormalGram_mid_mEmb
import Theorems.hex_bf.hex_ba.Thm_GlobalTheory_Amp_NormalGram_top_mEmb
import Theorems.hex_40.hex_44.Thm_GlobalTheory_Amp_NormalGram_top_pEl
import Theorems.hex_5c.hex_ef.Thm_GlobalTheory_Amp_NormalGram_top_uEmb
import Theorems.hex_69.hex_7d.Thm_GlobalTheory_Amp_NormalGram_top_uEmb_iff
import Theorems.hex_dc.hex_e2.Thm_GlobalTheory_Amp_NormalGram_mid_pEl
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_Amp_NormalGram_mem_lastZeroOrthImageSubspace_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a9.hex_cc.Thm_GlobalTheory_Amp_NfMid_herm_mid
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_Amp_UEmb_idx_cases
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalGram
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormalGram
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hz' : inWb k r z') (g : Mat k r)
    (hH : ∀ w, w ∈ Hcom k r z z' g ⊔ Xsp k r ↔ ∀ a : Fin (r + 1), herm (Hpk k r) w (fvec k r z' a) = 0)
    (B : Fin r → Fin (k + 1) → ℂ) (S u t : Matrix (Fin r) (Fin r) ℂ) (hu : IsUnit u.det) (ht : IsUnit t.det)
    (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (v : EuclideanSpace ℂ (Fin (2 * r + k + 1))) :
    v ∈ Ppos k r z z' g (pEl k r B S * uEmb k r u * (uEmb k r t * mEmb k r m)) ↔
      inWb k r v.ofLp ∧ WithLp.toLp 2 (mid k r v.ofLp) ∈ P0 k m (mid k r z') := by
  set x := pEl k r B S * uEmb k r u * (uEmb k r t * mEmb k r m) with hx
  have hxv : x *ᵥ v.ofLp = pEl k r B S *ᵥ (uEmb k r u *ᵥ (uEmb k r t *ᵥ (mEmb k r m *ᵥ v.ofLp))) := by
    simp only [hx, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have htop : (∀ a, (x *ᵥ v.ofLp) (esI k r a) = 0) ↔ ∀ a, v.ofLp (esI k r a) = 0 := by
    simp only [hxv, top_pEl]
    rw [top_uEmb_iff u hu, top_uEmb_iff t ht]
    simp only [top_mEmb]
  have hmid : (∀ a, v.ofLp (esI k r a) = 0) → mid k r (x *ᵥ v.ofLp) = m *ᵥ mid k r v.ofLp := by
    intro h
    rw [hxv, mid_pEl, mid_uEmb, mid_uEmb, mid_mEmb]
    exact top_uEmb _ _ (top_uEmb _ _ (by simpa only [top_mEmb] using h))
  have hf : (∀ a : Fin (r + 1), herm (Hpk k r) (x *ᵥ v.ofLp) (fvec k r z' a) = 0) ↔
      (∀ a, (x *ᵥ v.ofLp) (esI k r a) = 0) ∧ herm (Hpk k r) (x *ᵥ v.ofLp) z' = 0 := by
    constructor
    · intro h
      refine ⟨fun a => ?_, ?_⟩
      · have := h a.castSucc
        rw [← herm_eI (x *ᵥ v.ofLp) a]
        simpa [fvec] using this
      · simpa [fvec] using h (Fin.last r)
    · rintro ⟨h1, h2⟩ a
      unfold fvec
      split_ifs
      · rw [herm_eI]; exact h1 _
      · exact h2
  have hm : v ∈ Ppos k r z z' g x ↔ Hpk k r *ᵥ v.ofLp = v.ofLp ∧ x *ᵥ v.ofLp ∈ Hcom k r z z' g ⊔ Xsp k r := by
    simp only [Ppos, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker, Matrix.toLin'_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    rfl
  rw [hm, hH, hf, htop, mem_lastZeroOrthImageSubspace_iff, herm_mid _ _ hz']
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hmid h2] at h3
    refine ⟨?_, ?_, h3⟩
    · intro i hi
      rcases idx_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, rfl⟩
      · rw [← h1, H_eI]; exact h2 a
      · have := b.2
        have e : (wI k r b).val = r + b.val := rfl
        omega
      · exact h2 a
    · have := congrFun h1 (wI k r (Fin.last k))
      rw [H_wI, if_pos rfl] at this
      show v.ofLp (wI k r (Fin.last k)) = 0
      linear_combination (-1 / 2 : ℂ) * this
  · rintro ⟨h1, h2, h3⟩
    have he : ∀ a, v.ofLp (eI k r a) = 0 := fun a => h1 _ (Or.inl a.2)
    have hs : ∀ a, v.ofLp (esI k r a) = 0 := fun a => h1 _ (Or.inr (by have := a.2; simp only [esI]; omega))
    refine ⟨?_, hs, by rw [hmid hs]; exact h3⟩
    funext i
    rcases idx_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, rfl⟩
    · rw [H_eI, he, hs]
    · rw [H_wI]
      split_ifs with hb
      · have : v.ofLp (wI k r b) = 0 := by rw [hb]; exact h2
        rw [this, mul_zero]
      · rw [one_mul]
    · rw [H_esI, he, hs]
end GlobalTheory.Amp.NormalGram
