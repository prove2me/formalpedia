-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Box.af_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:35.226212+00:00
-- url     : https://prove2.me/submissions/b657adc2-f12b-4ecd-83d8-d73e31989ee6

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Box
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Box
theorem _root_.solution (x : Af F) (W : Set (Af F)) (hW : W ∈ 𝓝 x) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∃ U : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F),
      (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ v, v ∉ S → U v ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
      ∀ y : Af F, (∀ v ∈ S, y v ∈ U v) →
        (∀ v, v ∉ S → y v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) → y ∈ W := by
  classical
  let R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let A := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  have hAo : ∀ v, IsOpen (A v) := fun v => Valued.isOpen_valuationSubring _
  have hx : Set.Finite {v | x v ∉ A v} := x.2
  let S0 : Finset (HeightOneSpectrum (𝓞 F)) := hx.toFinset
  have hS0 : ∀ v, v ∉ S0 → x v ∈ A v := by
    intro v hv
    by_contra h
    exact hv (by simpa [S0] using h)
  have hS : Filter.cofinite ≤ Filter.principal ((S0 : Set (HeightOneSpectrum (𝓞 F)))ᶜ) := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
    exact S0.finite_toSet
  have hemb := RestrictedProduct.isOpenEmbedding_inclusion_principal (R := R) hAo hS
  have hr : ∀ y : Af F, (∀ v, v ∉ S0 → y v ∈ A v) →
      y ∈ Set.range (RestrictedProduct.inclusion R A hS) := by
    intro y hy
    rw [RestrictedProduct.range_inclusion]
    exact Filter.eventually_principal.2 fun v hv => hy v hv
  obtain ⟨x', hx'⟩ := hr x hS0
  have hW' : RestrictedProduct.inclusion R A hS ⁻¹' W ∈ 𝓝 x' :=
    hemb.continuous.continuousAt.preimage_mem_nhds (by rw [hx']; exact hW)
  rw [(RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)
    (S := (S0 : Set (HeightOneSpectrum (𝓞 F)))ᶜ)).isInducing.nhds_eq_comap, Filter.mem_comap] at hW'
  obtain ⟨t, ht, htW⟩ := hW'
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, u, hu, hIu⟩ := ht
  have hval : ∀ v, x' v = x v := fun v => by rw [← hx']; rfl
  refine ⟨S0 ∪ hI.toFinset, fun v => u v ∩ (if v ∈ S0 then Set.univ else A v), ?_, ?_, ?_⟩
  · intro v
    refine Filter.inter_mem (by rw [← hval]; exact hu v) ?_
    by_cases h : v ∈ S0
    · simp [h]
    · simpa [h] using (hAo v).mem_nhds (hS0 v h)
  · intro v hv z hz
    have h : v ∉ S0 := fun h => hv (Finset.mem_union_left _ h)
    have h2 := hz.2
    rw [if_neg h] at h2
    exact h2
  · intro y hy1 hy2
    have hyA : ∀ v, v ∉ S0 → y v ∈ A v := by
      intro v hv
      by_cases h : v ∈ S0 ∪ hI.toFinset
      · simpa [hv] using (hy1 v h).2
      · exact hy2 v h
    obtain ⟨y', hy'⟩ := hr y hyA
    have hval' : ∀ v, y' v = y v := fun v => by rw [← hy']; rfl
    have : y' ∈ RestrictedProduct.inclusion R A hS ⁻¹' W := by
      refine htW (hIu fun v hv => ?_)
      have hv' : v ∈ S0 ∪ hI.toFinset := Finset.mem_union_right _ (by simpa using hv)
      show y' v ∈ u v
      rw [hval']
      exact (hy1 v hv').1
    have hz : RestrictedProduct.inclusion R A hS y' ∈ W := this
    rw [hy'] at hz
    exact hz
end GlobalTheory.CompanionTheory.PlaneSA.Box
