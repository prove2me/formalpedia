-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tns_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:05.432642+00:00
-- url     : https://prove2.me/submissions/12a777ad-fa78-4545-a189-d2e564aab64a

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Theorems.hex_5c.hex_76.Thm_Formalism_IndefR_Eqv_G5_tnsCoord_continuous
import Theorems.hex_0c.hex_36.Thm_Formalism_IndefR_Eqv_G5_tnsCoord_inclR
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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


section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
section Basis
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
end Basis
private theorem module_finite_F_E : Module.Finite F E := by
  first
    | infer_instance
    | exact Module.Finite.of_restrictScalars_finite ℚ F E
private theorem exists_isOpen_nhd_zero_algebraMap_discrete : ∃ V : Set (AF F), IsOpen V ∧ (0 : AF F) ∈ V ∧
    ∀ a : F, algebraMap F (AF F) a ∈ V → a = 0 := by
  refine ⟨{x : AF F | (∀ w, ‖x.1 w‖ < 1) ∧
     ∀ v, x.2 v ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v}, ?_, ?_, ?_⟩
  · have hA : IsOpen {x : AF F | ∀ w, ‖x.1 w‖ < 1} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun w =>
        isOpen_lt ((continuous_apply w).comp continuous_fst).norm continuous_const
    have hB : IsOpen {x : AF F |
        ∀ v, x.2 v ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v} :=
      by
      have hO : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
          IsOpen (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v :
            Set (IsDedekindDomain.HeightOneSpectrum.adicCompletion F v)) := by
        intro v
        first
          | exact Valued.isOpen_valuationSubring _
          | exact Valued.valuationSubring_isOpen _
          | exact (Valued.isOpen_integer _)
          | exact IsDedekindDomain.HeightOneSpectrum.isOpen_adicCompletionIntegers v
      exact (RestrictedProduct.isOpen_forall_mem hO).preimage continuous_snd
    exact hA.inter hB
  · refine ⟨fun w => ?_, fun v => ?_⟩
    swap
    · have hz2 : (0 : AF F).2 v = 0 := rfl
      rw [hz2]
      exact zero_mem _
    have hz : (0 : AF F).1 w = 0 := rfl
    rw [hz, norm_zero]
    exact zero_lt_one
  · rintro a ⟨h1, h2⟩
    classical
    have hv : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 := by
      intro v
      have h3 := h2 v
      first
        | simpa using h3
        | (rw [NumberField.AdeleRing.algebraMap_snd_apply,
             IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
             IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
           exact h3)
    have hw : ∀ w : NumberField.InfinitePlace F, w a < 1 := by
      intro w
      have h3 := h1 w
      first
        | simpa using h3
        | (rw [NumberField.AdeleRing.algebraMap_fst_apply,
             NumberField.InfinitePlace.Completion.norm_coe] at h3
           exact h3)
    obtain ⟨x, rfl⟩ : a ∈ (algebraMap (𝓞 F) F).range := by
      first
        | exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F a hv
        | exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one a hv
    obtain ⟨w0⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    have hnn : ∀ w : NumberField.InfinitePlace F, 0 ≤ w (algebraMap (𝓞 F) F x) := by
      intro w
      first
        | positivity
        | exact w.nonneg _
        | exact apply_nonneg w _
    have hle : ∏ w ∈ Finset.univ.erase w0, w (algebraMap (𝓞 F) F x) ^ w.mult ≤ 1 :=
      Finset.prod_le_one (fun w _ => pow_nonneg (hnn w) _)
        fun w _ => pow_le_one₀ (hnn w) (hw w).le
    have hm : w0.mult ≠ 0 := by
      first
        | exact NumberField.InfinitePlace.mult_ne_zero
        | exact (NumberField.InfinitePlace.mult_pos).ne'
    have hlt : w0 (algebraMap (𝓞 F) F x) ^ w0.mult < 1 := pow_lt_one₀ (hnn w0) (hw w0) hm
    have hprod : ∏ w : NumberField.InfinitePlace F, w (algebraMap (𝓞 F) F x) ^ w.mult < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w0)]
      calc _ ≤ w0 (algebraMap (𝓞 F) F x) ^ w0.mult * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg (hnn w0) _)
        _ < 1 := by rwa [mul_one]
    rw [NumberField.InfinitePlace.prod_eq_abs_norm] at hprod
    have hq : Algebra.norm ℚ (algebraMap (𝓞 F) F x) = (Algebra.norm ℤ x : ℚ) :=
      (Algebra.coe_norm_int x).symm
    rw [hq] at hprod
    have hz : |Algebra.norm ℤ x| < 1 := by exact_mod_cast hprod
    have hx0 : x = 0 := Algebra.norm_eq_zero_iff.mp (Int.abs_lt_one_iff.mp hz)
    rw [hx0, map_zero]
end Formalism.IndefR.Eqv.G5
end
end

set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution : ∃ V : Set (AF F ⊗[F] E), IsOpen V ∧ (0 : AF F ⊗[F] E) ∈ V ∧
    ∀ e : E, inclR (AF F) e ∈ V → e = 0 := by
  obtain ⟨V0, hV0, h0, hV⟩ := exists_isOpen_nhd_zero_algebraMap_discrete (F := F)
  haveI := module_finite_F_E (F := F) (E := E)
  have b := Module.finBasis F E
  refine ⟨(tnsCoord b) ⁻¹' Set.univ.pi (fun _ => V0), ?_, ?_, ?_⟩
  · exact (isOpen_set_pi Set.finite_univ fun _ _ => hV0).preimage (tnsCoord_continuous b)
  · rw [Set.mem_preimage, map_zero, Set.mem_univ_pi]
    intro _
    exact h0
  · intro e he
    rw [Set.mem_preimage, Set.mem_univ_pi] at he
    rw [← b.repr.map_eq_zero_iff]
    ext k
    rw [Finsupp.coe_zero, Pi.zero_apply]
    apply hV
    rw [← tnsCoord_inclR b e k]
    exact he k
end Formalism.IndefR.Eqv.G5
