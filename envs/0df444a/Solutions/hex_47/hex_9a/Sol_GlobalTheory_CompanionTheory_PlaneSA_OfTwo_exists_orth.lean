-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:34:28.421964+00:00
-- url     : https://prove2.me/submissions/92216df3-cfed-4894-a9e9-c20f22dded1d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Theorems.hex_b0.hex_18.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_hf_add_right
import Theorems.hex_28.hex_0b.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_hf_smul_right
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_hf_add_left
import Theorems.hex_f1.hex_f7.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_hf_smul_left
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_hf_conj
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_orth_of_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    (hfix : ∀ x : E, σ x = x → ∃ t : F, algebraMap F E t = x) {u₀ u₁ : Fin M → E}
    (hd : PlaneND σ J u₀ u₁) :
    ∃ (v₀ v₁ : Fin M → E) (a b : F), a ≠ 0 ∧ b ≠ 0 ∧ hf σ J v₀ v₀ = algebraMap F E a ∧
      hf σ J v₁ v₁ = algebraMap F E b ∧ hf σ J v₀ v₁ = 0 ∧ hf σ J v₁ v₀ = 0 ∧
      ∀ x, (hf σ J u₀ x = 0 ∧ hf σ J u₁ x = 0) ↔ (hf σ J v₀ x = 0 ∧ hf σ J v₁ x = 0) := by
  by_cases hp : hf σ J u₀ u₀ = 0
  · by_cases hr : hf σ J u₁ u₁ = 0
    ·
      set q := hf σ J u₀ u₁ with hqd
      have hσq : σ q = hf σ J u₁ u₀ := hf_conj hσ hJ u₀ u₁
      have hq : q * σ q ≠ 0 := by
        intro h0
        apply hd
        rw [hp, hr, ← hσq, ← hqd, h0]; simp
      set w₀ : Fin M → E := u₀ + σ q • u₁ with hw
      have e1 : hf σ J w₀ u₁ = q := by
        rw [hw, hf_add_left, hf_smul_left, hr, mul_zero, add_zero]
      have e2 : hf σ J u₁ w₀ = σ q := by
        rw [hw, hf_add_right, hf_smul_right, hr, mul_zero, add_zero, hσq]
      have e3 : hf σ J w₀ w₀ = 2 * (q * σ q) := by
        conv_lhs => rw [hw, hf_add_right, hf_smul_right]
        rw [← hw, e1, hw, hf_add_left, hf_smul_left, hp, ← hσq, hσ, zero_add]
        ring
      have hw0 : hf σ J w₀ w₀ ≠ 0 := by
        haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
        rw [e3]; exact mul_ne_zero two_ne_zero hq
      have hnd : PlaneND σ J w₀ u₁ := by
        change hf σ J w₀ w₀ * hf σ J u₁ u₁ - hf σ J w₀ u₁ * hf σ J u₁ w₀ ≠ 0
        rw [hr, e1, e2, mul_zero, zero_sub]
        exact neg_ne_zero.2 hq
      obtain ⟨v₀, v₁, a, b, ha, hb, h1, h2, h3, h4, h5⟩ := orth_of_ne hσ hJ hfix hw0 hnd
      refine ⟨v₀, v₁, a, b, ha, hb, h1, h2, h3, h4, fun x => Iff.trans ?_ (h5 x)⟩
      have e : hf σ J w₀ x = hf σ J u₀ x + σ (σ q) * hf σ J u₁ x := by
        rw [hw, hf_add_left, hf_smul_left]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨by rw [e, h0, h1]; simp, h1⟩
      · rintro ⟨h0, h1⟩
        refine ⟨?_, h1⟩
        rw [e, h1] at h0
        simpa using h0
    · have hnd : PlaneND σ J u₁ u₀ := by
        have : hf σ J u₁ u₁ * hf σ J u₀ u₀ - hf σ J u₁ u₀ * hf σ J u₀ u₁ =
            hf σ J u₀ u₀ * hf σ J u₁ u₁ - hf σ J u₀ u₁ * hf σ J u₁ u₀ := by ring
        change hf σ J u₁ u₁ * hf σ J u₀ u₀ - hf σ J u₁ u₀ * hf σ J u₀ u₁ ≠ 0
        rw [this]
        exact hd
      obtain ⟨v₀, v₁, a, b, ha, hb, h1, h2, h3, h4, h5⟩ := orth_of_ne hσ hJ hfix hr hnd
      exact ⟨v₀, v₁, a, b, ha, hb, h1, h2, h3, h4, fun x => Iff.trans and_comm (h5 x)⟩
  · exact orth_of_ne hσ hJ hfix hp hd
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
