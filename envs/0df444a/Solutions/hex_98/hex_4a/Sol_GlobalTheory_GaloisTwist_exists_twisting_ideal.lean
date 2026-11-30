-- Prove2me | solution 1 for GlobalTheory.GaloisTwist.exists_twisting_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:30:09.144248+00:00
-- url     : https://prove2.me/submissions/8a4b2afc-0245-4b5d-a50f-3abe149f850b

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
import Theorems.hex_70.hex_c9.Thm_GlobalTheory_GaloisTwist_map_mem_div
import Theorems.hex_8a.hex_90.Thm_GlobalTheory_GaloisTwist_gal_comm
import Theorems.hex_b1.hex_b2.Thm_GlobalTheory_GaloisTwist_conj_mul_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_b5.hex_9a.Thm_Formalism_HC_Der_kc_diff_smul_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_27.Thm_Formalism_HC_HostRaw_conj_mul_conj
import Theorems.hex_b3.hex_b2.Thm_Formalism_HC_HostRaw_gal_comm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
namespace GlobalTheory.GaloisTwist
theorem _root_.solution (D : D7) (σ : D.host.E ≃ₐ[ℚ] D.host.E) :
    ∃ C : Set D.host.E,
      (∀ c ∈ C, ∀ d ∈ C, D.host.conj c * d ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) ∧
      (∃ (ι : Type) (_ : Fintype ι) (c d : ι → D.host.E), (∀ i, c i ∈ C) ∧ (∀ i, d i ∈ C) ∧
        ∑ i, D.host.conj (c i) * d i = 1) ∧
      (∀ a ∈ D.host.AA0, ∀ c ∈ C, σ a * D.host.conj c ∈ D.host.AA0) ∧
      (∀ a ∈ D.host.AA0, ∀ d ∈ C, σ.symm (a * d) ∈ D.host.AA0) := by
  set b : Ideal (𝓞 D.host.E) := D.host.𝔟 with hb
  set k := D.host.conj with hk
  have hkk : k * k = 1 := conj_mul_conj D
  have hne : differentIdeal (𝓞 D.host.K) (𝓞 D.host.E) ≠ ⊥ := differentIdeal_ne_bot
  have hspec : differentIdeal (𝓞 D.host.K) (𝓞 D.host.E) = b * (k • b) := D.host.𝔟_spec.1
  have hfix : σ • differentIdeal (𝓞 D.host.K) (𝓞 D.host.E) = differentIdeal (𝓞 D.host.K) (𝓞 D.host.E) :=
    Formalism.HC.Der.kc_diff_smul_eq D.host.toHostRaw σ
  rw [hspec, smul_mul', smul_smul, gal_comm D σ k, ← smul_smul] at hfix
  have hne' := hne
  rw [hspec] at hne hne'
  rw [← hfix] at hne'
  have n1 : b ≠ ⊥ := left_ne_zero_of_mul hne
  have n2 : k • b ≠ ⊥ := right_ne_zero_of_mul hne
  have n3 : σ • b ≠ ⊥ := left_ne_zero_of_mul hne'
  have n4 : k • σ • b ≠ ⊥ := right_ne_zero_of_mul hne'
  have hfix' := congrArg (fun I : Ideal (𝓞 D.host.E) => (I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)) hfix
  simp only [FractionalIdeal.coeIdeal_mul] at hfix'
  have g1 := fun x => map_mem_div k (I := b) n3 (x := x)
  have g2 := fun x => map_mem_div k (I := k • b) n4 (x := x)
  have g3 := fun x => map_mem_div σ (I := ⊤) n1 (x := x)
  have g4 := fun x => map_mem_div σ⁻¹ (I := ⊤) n3 (x := x)
  have htop : ∀ s : D.host.E ≃ₐ[ℚ] D.host.E, s • (⊤ : Ideal (𝓞 D.host.E)) = ⊤ := fun s => by
    rw [← Ideal.one_eq_top, smul_one]
  simp only [smul_smul k k, hkk, one_smul] at g2
  rw [htop, FractionalIdeal.coeIdeal_top, one_div, one_div] at g3
  rw [htop, inv_smul_smul, FractionalIdeal.coeIdeal_top, one_div, one_div] at g4
  have hA : D.host.AA0 = ((b : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E))⁻¹ := rfl
  rw [hA]
  rw [Ne, ← FractionalIdeal.coeIdeal_eq_zero (K := D.host.E)] at n1 n2 n3 n4
  generalize ((k • σ • b : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = Z at *
  generalize ((σ • b : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = Y at *
  generalize ((k • b : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = X at *
  generalize ((b : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = B at *
  have e0 : X / Z = Y / B := by
    rw [div_eq_div_iff n4 n1, hfix', mul_comm]
  rw [e0] at g1 g2
  have e1 : Y / B * (B / Y) = 1 := by field_simp
  have e2 : Y⁻¹ * (Y / B) = B⁻¹ := by field_simp
  have e3 : B⁻¹ * (B / Y) = Y⁻¹ := by field_simp
  refine ⟨{x | x ∈ B / Y}, fun c hc d hd => ?_, ?_, fun a ha c hc => ?_, fun a ha d hd => ?_⟩
  · have := FractionalIdeal.mul_mem_mul (g1 c hc) hd
    rw [e1, FractionalIdeal.mem_one_iff] at this
    exact this
  · have h1 : (1 : D.host.E) ∈ ((Y / B : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :
        Submodule (𝓞 D.host.E) D.host.E) * ((B / Y : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :
        Submodule (𝓞 D.host.E) D.host.E) := by
      rw [← FractionalIdeal.coe_mul, e1]
      exact FractionalIdeal.one_mem_one _
    generalize (1 : D.host.E) = t at h1
    refine Submodule.mul_induction_on h1 (fun m hm n hn => ?_) ?_
    · refine ⟨Unit, inferInstance, fun _ => k m, fun _ => n, fun _ => g2 m hm, fun _ => hn, ?_⟩
      rw [Finset.sum_const, ← AlgEquiv.mul_apply, hkk]
      simp
    · rintro x y ⟨ι, _, c, d, hc, hd, rfl⟩ ⟨ι', _, c', d', hc', hd', rfl⟩
      refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim d d', ?_, ?_, ?_⟩
      · rintro (i | i); exacts [hc i, hc' i]
      · rintro (i | i); exacts [hd i, hd' i]
      · simp [Fintype.sum_sum_type]
  · rw [← e2]
    exact FractionalIdeal.mul_mem_mul (g3 a ha) (g1 c hc)
  · refine g4 _ ?_
    rw [← e3]
    exact FractionalIdeal.mul_mem_mul ha hd
end GlobalTheory.GaloisTwist
