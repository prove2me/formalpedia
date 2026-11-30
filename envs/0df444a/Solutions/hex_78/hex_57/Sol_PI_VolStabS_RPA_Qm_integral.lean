-- Prove2me | solution 1 for PI.VolStabS.RPA.Qm_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:11.416867+00:00
-- url     : https://prove2.me/submissions/edfb1f9a-69dc-4e75-aa1e-cd7a7a24dd6f

import Mathlib
import Definitions.hex_08.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ESSymmApply
import Definitions.hex_18.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_e3.Thm_PI_VolStabS_RPA_tl_split
import Theorems.hex_8e.hex_c3.Thm_PI_VolStabS_RPA_tl_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open PI PI.VolStabS PI.VolStabS.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable {m : ∀ i, Measure (W i)} {L : ∀ i, Set (W i)} [∀ i, SigmaFinite (m i)]
namespace PI.VolStabS.RPA
theorem _root_.solution [DecidableEq ι] (hfin : ∀ i, m i (L i) ≠ ⊤) (hT : TailH m L)
    {S T : Finset ι} (hST : S ⊆ T) (g : ∀ i, W i → ℂ) (hg : ∀ i, Integrable (g i) (m i)) :
    Integrable (fun z => ∏ j ∈ T.subtype (fun i => i ∉ S), g j.1 (z j)) (Qm m L S) ∧
    ∫ z, ∏ j ∈ T.subtype (fun i => i ∉ S), g j.1 (z j) ∂Qm m L S =
      (∏ i ∈ T \ S, ∫ w, g i w ∂(mu m L S i)) * (tl m L T : ℂ) := by
  classical
  by_cases h : ∀ i ∉ S, m i (L i) ≠ 0 ∧ m i (L i) ≠ ∞
  · haveI : ∀ i : {i // i ∉ S}, IsProbabilityMeasure (Pn m L i.1) :=
      fun i => Pn_prob m L (h i.1 i.2)
    have hQ : Qm m L S = tl m L S • Measure.infinitePi (fun i : {i // i ∉ S} => Pn m L i.1) := by
      unfold Qm
      rw [dif_pos h]
    set J := T.subtype (fun i => i ∉ S) with hJ
    have hgP : ∀ j : J, Integrable (g j.1.1) (Pn m L j.1.1) := by
      intro j
      exact ((hg _).restrict).smul_measure (ENNReal.inv_ne_top.mpr (h _ j.1.2).1)
    have hF : Integrable (fun y : (j : J) → W j.1.1 => ∏ j : J, g j.1.1 (y j))
        (Measure.pi fun j : J => Pn m L j.1.1) := Integrable.fintype_prod_dep hgP
    have hmap : (Measure.infinitePi (fun i : {i // i ∉ S} => Pn m L i.1)).map J.restrict
        = Measure.pi fun j : J => Pn m L j.1.1 := Measure.infinitePi_map_restrict _
    have hfun : (fun z : (i : {i // i ∉ S}) → W i.1 => ∏ j ∈ J, g j.1 (z j))
        = (fun y : (j : J) → W j.1.1 => ∏ j : J, g j.1.1 (y j)) ∘ J.restrict := by
      funext z
      simp only [Function.comp_apply, Finset.restrict]
      exact (Finset.prod_coe_sort J (fun j => g j.1 (z j))).symm
    have hmeas : AEMeasurable (J.restrict : ((i : {i // i ∉ S}) → W i.1) → _)
        (Measure.infinitePi (fun i : {i // i ∉ S} => Pn m L i.1)) :=
      (Finset.measurable_restrict J).aemeasurable
    have hF' := hF
    rw [← hmap] at hF'
    have hint : Integrable (fun z : (i : {i // i ∉ S}) → W i.1 => ∏ j ∈ J, g j.1 (z j))
        (Measure.infinitePi (fun i : {i // i ∉ S} => Pn m L i.1)) := by
      rw [hfun]
      exact (integrable_map_measure hF'.aestronglyMeasurable hmeas).mp hF'
    have hI : ∫ z, ∏ j ∈ J, g j.1 (z j) ∂(Measure.infinitePi (fun i : {i // i ∉ S} => Pn m L i.1))
        = ∫ y, ∏ j : J, g j.1.1 (y j) ∂(Measure.pi fun j : J => Pn m L j.1.1) := by
      rw [hfun, ← hmap]
      exact (integral_map hmeas hF'.aestronglyMeasurable).symm
    refine ⟨by rw [hQ]; exact hint.smul_measure_nnreal, ?_⟩
    have hJprod : ∀ f : ι → ℂ, ∏ j : J, f j.1.1 = ∏ i ∈ T \ S, f i := by
      intro f
      rw [Finset.prod_coe_sort J (fun j => f j.1), Finset.sdiff_eq_filter, ← Finset.subtype_map]
      exact (Finset.prod_subtype_map_embedding (fun _ _ => rfl)).symm
    have key : ∀ i ∈ T \ S, ((am m L i : ℝ) : ℂ) * ∫ w, g i w ∂(Pn m L i)
        = ∫ w, g i w ∂(mu m L S i) := by
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      obtain ⟨h0, htop⟩ := h i hiS
      have hone : ((am m L i : ℝ) : ℂ) * (((m i (L i))⁻¹).toReal : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, am, ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.toReal_mul,
          ENNReal.mul_inv_cancel h0 htop, ENNReal.toReal_one, Complex.ofReal_one]
      rw [show Pn m L i = (m i (L i))⁻¹ • (m i).restrict (L i) from rfl,
        show mu m L S i = (m i).restrict (L i) by simp [mu, hiS],
        integral_smul_measure, Complex.real_smul, ← mul_assoc, hone, one_mul]
    rw [hQ, integral_smul_nnreal_measure, hI, integral_fintype_prod_eq_prod]
    rw [hJprod (fun i => ∫ w, g i w ∂(Pn m L i))]
    rw [tl_split hT hST, NNReal.smul_def, Complex.real_smul, NNReal.coe_mul, NNReal.coe_prod,
      Complex.ofReal_mul, Complex.ofReal_prod, ← Finset.prod_congr rfl key, Finset.prod_mul_distrib]
    ring
  · have hQ : Qm m L S = 0 := by
      unfold Qm
      rw [dif_neg h]
    rw [hQ]
    refine ⟨integrable_zero_measure, ?_⟩
    rw [integral_zero_measure]
    push_neg at h
    obtain ⟨i, hiS, hi⟩ := h
    have h0 : m i (L i) = 0 := by
      by_contra h0
      exact hfin i (hi h0)
    by_cases hiT : i ∈ T
    · rw [Finset.prod_eq_zero (i := i) (Finset.mem_sdiff.mpr ⟨hiT, hiS⟩)]
      · simp
      · have hz : mu m L S i = 0 := by simp [mu, hiS, Measure.restrict_eq_zero.mpr h0]
        rw [hz, integral_zero_measure]
    · rw [tl_zero hT hiT (by simp [am, h0])]
      simp
end PI.VolStabS.RPA
