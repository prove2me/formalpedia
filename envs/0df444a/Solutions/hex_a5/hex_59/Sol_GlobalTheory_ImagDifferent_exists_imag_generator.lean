-- Prove2me | solution 1 for GlobalTheory.ImagDifferent.exists_imag_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:06:57.998056+00:00
-- url     : https://prove2.me/submissions/f066da31-633f-41d5-9214-0d0e5088d717

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
import Theorems.hex_94.hex_40.Thm_GlobalTheory_ImagDifferent_exists_local_generator
import Theorems.hex_30.hex_a7.Thm_GlobalTheory_ImagDifferent_forall_trace_iff
import Theorems.hex_80.hex_a3.Thm_GlobalTheory_ImagDifferent_exists_imag_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_5c.Thm_GlobalTheory_SnMass_SkewVol_differentIdeal_eq_map_of_unramified
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.ImagDifferent
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ImagDifferent
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ v : HeightOneSpectrum (𝓞 F), ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ ∧
    ∃ s : 𝓞 F, s ∉ v.asIdeal ∧
    (∀ t : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * t))) → IsIntegral ℤ (δ * t)) ∧
    (∀ t : E, IsIntegral ℤ (δ * t) → ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * (algebraMap F E (s : F) * t)))) := by
  intro F E _ _ _ _ _ σ h hu v
  obtain ⟨y, hy, s₁, hs₁, hyy⟩ := exists_imag_unit σ h v
  obtain ⟨f, hf, hf0, s₂, hs₂, hloc⟩ :=
    exists_local_generator (differentIdeal ℤ (𝓞 F)) differentIdeal_ne_bot v
  have hdiff := GlobalTheory.SnMass.SkewVol.differentIdeal_eq_map_of_unramified (F := F) (E := E) inferInstance
  have key : ∀ a : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) = algebraMap F E (a : F) :=
    fun a => rfl
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hs₁
    have : s₁ = 0 := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E) (by rw [hyy]; simp)
    rw [this]; exact zero_mem _
  refine ⟨algebraMap F E (f : F) * y, ?_, ?_, s₁ * s₂, ?_, ?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · simpa using hf0
    · simpa using hy0
  · rw [map_mul, AlgHom.commutes, hy]; ring
  · exact fun hm => (v.isPrime.mem_or_mem hm).elim hs₁ hs₂
  · intro t ht
    have := (forall_trace_iff t).1 ht (algebraMap (𝓞 F) (𝓞 E) f * y)
      (by rw [hdiff]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hf))
    exact this
  · intro t ht
    rw [forall_trace_iff, hdiff]
    intro d hd
    have hd' : ∃ c : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) s₂ * d = algebraMap (𝓞 F) (𝓞 E) f * c := by
      have hle : (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 E)) ≤
          (Ideal.span {algebraMap (𝓞 F) (𝓞 E) f}).colon {algebraMap (𝓞 F) (𝓞 E) s₂} := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        obtain ⟨c, hc⟩ := hloc a ha
        rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, mul_comm, hc,
          map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      have := hle hd
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
      exact Ideal.mem_span_singleton.1 this
    obtain ⟨c, hc⟩ := hd'
    have hc' : algebraMap F E (s₂ : F) * (d : E) = algebraMap F E (f : F) * c :=
      congrArg (fun z : 𝓞 E => (z : E)) hc
    have hyy' : algebraMap F E (s₁ : F) = (y : E) * y :=
      congrArg (fun z : 𝓞 E => (z : E)) hyy
    have e : (d : E) * (algebraMap F E ((s₁ * s₂ : 𝓞 F) : F) * t) =
        ((y : E) * c) * (algebraMap F E (f : F) * y * t) := by
      have : ((s₁ * s₂ : 𝓞 F) : F) = (s₁ : F) * s₂ := rfl
      rw [this, map_mul, hyy']
      linear_combination ((y : E) * y * t) * hc'
    rw [e]
    exact (y.2.mul c.2).mul ht
end GlobalTheory.ImagDifferent
