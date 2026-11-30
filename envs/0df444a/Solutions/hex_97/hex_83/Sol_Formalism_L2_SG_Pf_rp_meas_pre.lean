-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rp_meas_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:52:14.341615+00:00
-- url     : https://prove2.me/submissions/063047c0-1f72-4232-b25f-0fb5200fdbbc

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_82.hex_dd.Thm_Formalism_L2_SG_Pf_rp_pre
import Theorems.hex_a6.hex_e9.Thm_Formalism_L2_SG_Pf_rp_N_pre
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} {Γ : Subgroup G} {D : Set G}
namespace Formalism.L2.SG.Pf
theorem _root_.solution [μ.IsMulLeftInvariant] [Countable Γ] (h : rr_FD μ Γ D) {r : G → G}
    (hr : ∀ y, ∃ γ ∈ Γ, r y = γ * y ∧ γ * y ∈ D) {g : G} (hg : RPres μ g) (hgi : RPres μ g⁻¹)
    {A : Set G} (hA : MeasurableSet A) :
    μ ((fun x => r (x * g)) ⁻¹' A ∩ D) = μ (A ∩ D) := by
  classical
  set B : Γ → Set G := fun γ => D ∩ (fun x => (γ : G) * x * g) ⁻¹' (D ∩ A) with hB
  set C : Γ → Set G := fun γ => (D ∩ A) ∩ (fun z => (γ : G)⁻¹ * z * g⁻¹) ⁻¹' D with hC
  have hBm : ∀ γ, MeasurableSet (B γ) := fun γ => by
    rw [hB]
    exact h.meas.inter ((h.meas.inter hA).preimage ((measurable_const_mul (γ : G)).mul_const g))
  have hCm : ∀ γ, MeasurableSet (C γ) := fun γ => by
    rw [hC]
    exact (h.meas.inter hA).inter (h.meas.preimage ((measurable_const_mul ((γ : G)⁻¹)).mul_const g⁻¹))
  have hBC : ∀ γ : Γ, μ (B γ) = μ (C γ) := by
    intro γ
    have hset : B γ = (fun x => x * g) ⁻¹' ((fun y => (γ : G) * y) ⁻¹' C γ) := by
      ext x
      simp only [hB, hC, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hx, h1, h2⟩
        refine ⟨⟨by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2⟩, ?_⟩
        simpa [mul_assoc] using hx
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨by simpa [mul_assoc] using h3, by simpa [mul_assoc] using h1,
          by simpa [mul_assoc] using h2⟩
    rw [hset, rp_pre hg, measure_preimage_mul]
  have hCU : (⋃ γ : Γ, C γ) = A ∩ D := by
    ext z
    simp only [hC, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨γ, ⟨hz1, hz2⟩, -⟩
      exact ⟨hz2, hz1⟩
    · rintro ⟨hz2, hz1⟩
      obtain ⟨γ', hγ', hy⟩ := h.cov (z * g⁻¹)
      refine ⟨⟨γ'⁻¹, Γ.inv_mem hγ'⟩, ⟨hz1, hz2⟩, ?_⟩
      simpa [mul_assoc] using hy
  have hCd : Pairwise (fun γ γ' : Γ => AEDisjoint μ (C γ) (C γ')) := by
    intro γ γ' hne
    refine measure_mono_null ?_ (rp_N_pre h hgi)
    intro z hz
    simp only [hC, Set.mem_inter_iff, Set.mem_preimage] at hz
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := hz
    show ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * (z * g⁻¹) ∈ D ∧ γ₂ * (z * g⁻¹) ∈ D
    refine ⟨(γ : G)⁻¹, Γ.inv_mem γ.2, (γ' : G)⁻¹, Γ.inv_mem γ'.2, ?_, ?_, ?_⟩
    · intro heq
      exact hne (Subtype.ext (inv_injective heq))
    · simpa [mul_assoc] using h1
    · simpa [mul_assoc] using h2
  have hBd : Pairwise (fun γ γ' : Γ => AEDisjoint μ (B γ) (B γ')) := by
    intro γ γ' hne
    refine measure_mono_null ?_ (rp_N_pre h hg)
    intro x hx
    simp only [hB, Set.mem_inter_iff, Set.mem_preimage] at hx
    obtain ⟨⟨-, h1, -⟩, -, h2, -⟩ := hx
    show ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * (x * g) ∈ D ∧ γ₂ * (x * g) ∈ D
    refine ⟨γ, γ.2, γ', γ'.2, fun heq => hne (Subtype.ext heq), ?_, ?_⟩
    · simpa [mul_assoc] using h1
    · simpa [mul_assoc] using h2
  have hΦ : ((fun x => r (x * g)) ⁻¹' A ∩ D : Set G) =ᵐ[μ] (⋃ γ : Γ, B γ) := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [compl_mem_ae_iff.mpr (rp_N_pre h hg)] with x hx
    have hx' : ¬ ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ γ₁ * (x * g) ∈ D ∧ γ₂ * (x * g) ∈ D := hx
    obtain ⟨γ₀, hγ₀, hr0, hD0⟩ := hr (x * g)
    simp only [hB, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hxA, hxD⟩
      refine ⟨⟨γ₀, hγ₀⟩, hxD, ?_, ?_⟩
      · simpa [mul_assoc] using hD0
      · rw [hr0] at hxA
        simpa [mul_assoc] using hxA
    · rintro ⟨γ, hxD, h1, h2⟩
      refine ⟨?_, hxD⟩
      have hγ : (γ : G) = γ₀ := by
        by_contra hne
        exact hx' ⟨(γ : G), γ.2, γ₀, hγ₀, hne, by simpa [mul_assoc] using h1, hD0⟩
      rw [hr0, ← hγ]
      simpa [mul_assoc] using h2
  rw [measure_congr hΦ, measure_iUnion₀ hBd (fun γ => (hBm γ).nullMeasurableSet), ← hCU,
    measure_iUnion₀ hCd (fun γ => (hCm γ).nullMeasurableSet)]
  exact tsum_congr hBC
end Formalism.L2.SG.Pf
