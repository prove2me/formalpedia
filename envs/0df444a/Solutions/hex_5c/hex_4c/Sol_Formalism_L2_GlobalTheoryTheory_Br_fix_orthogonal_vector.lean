-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.fix_orthogonal_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:40:15.636727+00:00
-- url     : https://prove2.me/submissions/006642ab-025e-4669-809b-6502fb89ed95

import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
import Theorems.hex_e1.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_Br_sig_natInv
import Theorems.hex_48.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_Br_galois_image_integers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_add_left
import Theorems.hex_69.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_add_right
import Theorems.hex_38.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_left
import Theorems.hex_a0.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_right
import Theorems.hex_d2.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_Br_length_inverse_bound
import Theorems.hex_10.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_Br_root_eq_one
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG Matrix
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {N N' : ℕ} (σ : E →+* E) (hσ : ∀ (φ : E →+* ℂ) (x : E), φ (σ x) = (starRingEnd ℂ) (φ x))
    (J : Matrix (Fin N) (Fin N) E) (J' : Matrix (Fin N') (Fin N') E)
    (hdef : ∀ (φ : E →+* ℂ) (x : Fin N → E), ∃ r : ℝ, 0 ≤ r ∧ φ (hform σ J x x) = r ∧ (r = 0 → x = 0))
    (ι : (Fin N' → E) →ₗ[E] (Fin N → E)) (z0 : Fin N → E)
    (hiso : ∀ x x', hform σ J (ι x) (ι x') = hform σ J' x x')
    (horth : ∀ x, hform σ J (ι x) z0 = 0 ∧ hform σ J z0 (ι x) = 0)
    (hspan : ∀ y, ∃ (x : Fin N' → E) (s : E), y = ι x + s • z0)
    (T : ℕ) (hTp : T.Prime) (hdeg : Module.finrank ℚ E < T - 1) (hzz : hform σ J z0 z0 = T)
    (L1 L2 : Submodule (𝓞 E) (Fin N' → E))
    (hsd2 : (∀ y, (∀ x ∈ L2, hform σ J' x y ∈ (algebraMap (𝓞 E) E).range) → y ∈ L2) ∧
      ∀ x ∈ L2, ∀ y ∈ L2, hform σ J' x y ∈ (algebraMap (𝓞 E) E).range)
    (γ : Matrix (Fin N) (Fin N) E) (hγ : ∀ x y, hform σ J (γ *ᵥ x) (γ *ᵥ y) = hform σ J x y)
    (hlat : Formalism.L2.Forms.mulLat γ (L1.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0}) =
      L2.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0})
    (P : Ideal (𝓞 E)) (hP : P.IsPrime) (hTP : (T : 𝓞 E) ∈ P)
    (hres : ∀ y : Fin N → E, (∀ w ∈ L1.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0},
        hform σ J w y ∈ (algebraMap (𝓞 E) E).range) →
      ∀ r r' : 𝓞 E, (r : E) = hform σ J z0 y → (r' : E) = hform σ J z0 (γ *ᵥ y) → r - r' ∈ P) :
    γ *ᵥ z0 = z0 := by
  have hT1 : 1 < T := hTp.one_lt
  have hT0 : (T : E) ≠ 0 := by exact_mod_cast hTp.ne_zero
  set z' : Fin N → E := (T : E)⁻¹ • z0 with hz'
  have hz0 : z0 = (T : E) • z' := by rw [hz', smul_smul, mul_inv_cancel₀ hT0, one_smul]

  have hzz' : (T : E) * hform σ J z' z' = 1 := by
    rw [hz', hform_smul_left, hform_smul_right, hzz, sig_natInv]; field_simp
  have hz0z' : hform σ J z0 z' = 1 := by
    rw [hz', hform_smul_right, hzz]; field_simp

  have memL : ∀ (L : Submodule (𝓞 E) (Fin N' → E)) w, w ∈ L.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0} →
      ∃ l ∈ L, ∃ r : 𝓞 E, w = ι l + (r : E) • z0 := by
    intro L w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨l, hl, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨l, hl, r, by rw [← algebraMap_smul E r z0]; rfl⟩

  have hd1 : ∀ w ∈ L1.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0},
      hform σ J w z' ∈ (algebraMap (𝓞 E) E).range := by
    intro w hw
    obtain ⟨l, _, r, rfl⟩ := memL L1 w hw
    rw [hform_add_left, hform_smul_left, hz', hform_smul_right, hform_smul_right, (horth l).1, hzz]
    have : (T : E)⁻¹ * 0 + σ (r : E) * ((T : E)⁻¹ * (T : E)) = σ (r : E) := by
      rw [mul_zero, zero_add, inv_mul_cancel₀ hT0, mul_one]
    rw [this]; exact galois_image_integers σ r

  have hd2 : ∀ w ∈ L2.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0},
      hform σ J w (γ *ᵥ z') ∈ (algebraMap (𝓞 E) E).range := by
    intro w hw
    rw [← hlat] at hw
    obtain ⟨w1, hw1, rfl⟩ := Submodule.mem_map.1 hw
    show hform σ J (γ *ᵥ w1) (γ *ᵥ z') ∈ _
    rw [hγ]; exact hd1 w1 hw1

  obtain ⟨y1, s, hys⟩ := hspan (γ *ᵥ z')
  have hy1 : y1 ∈ L2 := by
    apply hsd2.1
    intro x hx
    have hmem : ι x ∈ L2.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0} :=
      Submodule.mem_sup_left (Submodule.mem_map.2 ⟨x, hx, rfl⟩)
    have := hd2 _ hmem
    rwa [hys, hform_add_right, hform_smul_right, (horth x).1, mul_zero, add_zero, hiso] at this
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 E, (t : E) = s * T := by
    have hmem : z0 ∈ L2.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z0} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self z0)
    have := hd2 _ hmem
    rw [hys, hform_add_right, hform_smul_right, (horth y1).2, hzz, zero_add] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht⟩
  have hyt : γ *ᵥ z' = ι y1 + (t : E) • z' := by
    rw [hys, ht, hz0, smul_smul]

  have hγzz : (T : E) * hform σ J (γ *ᵥ z') (γ *ᵥ z') = 1 := by rw [hγ]; exact hzz'
  have hmemy : γ *ᵥ z' ∈ L2.map (ι.restrictScalars (𝓞 E)) ⊔ Submodule.span (𝓞 E) {z'} := by
    rw [hyt]
    refine Submodule.add_mem_sup (Submodule.mem_map.2 ⟨y1, hy1, rfl⟩) ?_
    have h := Submodule.smul_mem (Submodule.span (𝓞 E) {z'}) t (Submodule.mem_span_singleton_self z')
    rw [← algebraMap_smul E t z'] at h
    exact h
  have hint : ∀ x ∈ L2.map (ι.restrictScalars (𝓞 E)), ∃ a : 𝓞 E, (a : E) = hform σ J x x := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨a, ha⟩ := hsd2.2 l hl l hl
    refine ⟨a, ?_⟩
    show (a : E) = hform σ J (ι l) (ι l)
    rw [hiso]; exact ha
  have hzL : ∀ x ∈ L2.map (ι.restrictScalars (𝓞 E)), hform σ J x z' = 0 ∧ hform σ J z' x = 0 := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := Submodule.mem_map.1 hx
    refine ⟨?_, ?_⟩
    · show hform σ J (ι l) z' = 0
      rw [hz', hform_smul_right, (horth l).1, mul_zero]
    · show hform σ J z' (ι l) = 0
      rw [hz', hform_smul_left, (horth l).2, mul_zero]
  obtain ⟨b, ⟨k, hk, hbk⟩, hb⟩ :=
    length_inverse_bound σ hσ J hdef (L2.map (ι.restrictScalars (𝓞 E))) hint z' hzL T hT1 hzz' (γ *ᵥ z') hmemy hγzz

  have hbP : b - 1 ∈ P := by
    have h1 := hres z' hd1 1 b (by rw [hz0z']; simp) (by rw [hb, hform_smul_right, hz0z', mul_one])
    have : b - 1 = -(1 - b) := by ring
    rw [this]; exact P.neg_mem h1
  have hb1 : b = 1 := root_eq_one P T k b hTp hP hTP hk hbk hbP hdeg
  rw [hb1] at hb
  have : γ *ᵥ z' = z' := by rw [hb]; simp
  rw [hz0, Matrix.mulVec_smul, this]
end Formalism.L2.GlobalTheoryTheory.Br
