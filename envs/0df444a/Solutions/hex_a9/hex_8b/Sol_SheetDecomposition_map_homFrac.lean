-- Prove2me | solution 1 for SheetDecomposition.map_homFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:53:44.659514+00:00
-- url     : https://prove2.me/submissions/5b091f81-db64-492d-9f8c-7a4928257236

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_a6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_NumericalSegre
import Definitions.hex_fe.hex_b6.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPullB
import Theorems.hex_97.hex_57.Thm_SheetDecomposition_aeval_scale
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace SheetDecomposition
open ReciprocityTheory.ChartRestriction.G MvPolynomial
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers
section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
private theorem aeval_div_mem_fnField_of_multiHomog {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} {ι : K → Type}
    [Fintype K] [DecidableEq K] (z : (Σ b, ι b) → Ω) (hz : ∀ b, ∃ i, z ⟨b, i⟩ ≠ 0) {f g : MRing ι k} {b : K → ℕ}
    (hf : IsMultiHomog f b) (hg : IsMultiHomog g b) : aeval z f / aeval z g ∈ fnField k z := by
  choose i hi using hz
  let s : K → Ω := fun x => z ⟨x, i x⟩
  let w : (Σ b, ι b) → Ω := fun p => z p / s p.1
  have hwmem : ∀ p, w p ∈ fnField k z := fun p =>
    IntermediateField.subset_adjoin _ _ ⟨p, ⟨p.1, i p.1⟩, rfl, rfl⟩
  have hmem : ∀ h : MRing ι k, aeval w h ∈ fnField k z := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p n hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (hwmem n)
  have hzw : (fun p => s p.1 * w p) = z := by
    funext p
    have := hi p.1
    simp only [s, w]
    field_simp
  have e : ∀ h : MRing ι k, IsMultiHomog h b → aeval z h = (∏ x, s x ^ b x) * aeval w h := by
    intro h hh
    rw [← aeval_scale s w hh, hzw]
  have hP : (∏ x, s x ^ b x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (hi x)
  rw [e f hf, e g hg, mul_div_mul_left _ _ hP]
  exact div_mem (hmem f) (hmem g)
end
end SheetDecomposition
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G MvPolynomial
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
namespace SheetDecomposition
theorem _root_.solution [Fintype K] [DecidableEq K] {L : Type} [Field L] [Algebra k L] (P : Ideal (MRing ι k)) [P.IsPrime]
    (φ : FractionRing (MRing ι k ⧸ P) →ₐ[k] L) (c : Ω →ₐ[k] L) (t : K → L) (z : (Σ b, ι b) → Ω)
    (hz : ∀ b, ∃ i, z ⟨b, i⟩ ≠ 0) (ht : ∀ b, t b ≠ 0)
    (hφ : ∀ p, φ (algebraMap (MRing ι k ⧸ P) _ (Ideal.Quotient.mk P (X p))) = c (z p) * t p.1) :
    (homFracDegZero P).map φ = (fnField k z).map c := by
  let Ψ : MRing ι k →ₐ[k] L := φ.comp ((IsScalarTower.toAlgHom k (MRing ι k ⧸ P)
    (FractionRing (MRing ι k ⧸ P))).comp (Ideal.Quotient.mkₐ k P))
  have hΨX : ∀ p, Ψ (X p) = t p.1 * c (z p) := by
    intro p
    rw [mul_comm]
    exact hφ p
  have hΨ : ∀ {f : MRing ι k} {b : K → ℕ}, IsMultiHomog f b → Ψ f = (∏ x, t x ^ b x) * c (aeval z f) := by
    intro f b hf
    rw [MvPolynomial.aeval_unique Ψ]
    have hfun : (⇑Ψ ∘ X) = fun p => t p.1 * c (z p) := funext hΨX
    rw [hfun, aeval_scale t (fun p => c (z p)) hf]
    congr 1
    show _ = (c.comp (aeval z)) f
    rw [MvPolynomial.comp_aeval]
  have hT : ∀ b : K → ℕ, (∏ x, t x ^ b x) ≠ 0 := fun b =>
    Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (ht x)
  apply le_antisymm
  · unfold homFracDegZero
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, ⟨b, f, g, hf, hg, hgP, rfl⟩, rfl⟩
    rw [map_div₀]
    change Ψ f / Ψ g ∈ _
    rw [hΨ hf, hΨ hg, mul_div_mul_left _ _ (hT b), ← map_div₀]
    exact ⟨_, aeval_div_mem_fnField_of_multiHomog z hz hf hg, rfl⟩
  · unfold fnField
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, ⟨p, q, hpq, rfl⟩, rfl⟩
    by_cases hq : z q = 0
    · rw [hq, div_zero, map_zero]
      exact zero_mem _
    · have hXq : X q ∉ P := by
        intro hm
        have h0 : Ψ (X q) = 0 := by
          simp [Ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hm]
        rw [hΨX] at h0
        exact mul_ne_zero (ht q.1) ((map_ne_zero c).mpr hq) h0
      refine ⟨algebraMap _ (FractionRing (MRing ι k ⧸ P)) (Ideal.Quotient.mk P (X p)) /
        algebraMap _ (FractionRing (MRing ι k ⧸ P)) (Ideal.Quotient.mk P (X q)), ?_, ?_⟩
      · apply IntermediateField.subset_adjoin
        refine ⟨Pi.single q.1 1, X p, X q, ?_, ?_, hXq, rfl⟩
        · have h1 := isWeightedHomogeneous_X k (blockWeight ι) p
          simp only [blockWeight, hpq] at h1
          exact h1
        · exact isWeightedHomogeneous_X k (blockWeight ι) q
      · rw [map_div₀]
        change Ψ (X p) / Ψ (X q) = _
        rw [hΨX, hΨX, hpq, mul_div_mul_left _ _ (ht q.1), map_div₀]
end SheetDecomposition
