-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.character_linkage_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:12:14.127132+00:00
-- url     : https://prove2.me/submissions/a9769283-9611-46b5-85f5-1088e86faf29

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Theorems.hex_45.hex_68.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_circle_extend__b8a2ea7d6236
import Theorems.hex_b1.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_host_star_emb
import Theorems.hex_45.hex_b3.Thm_Formalism_FrobeniusOrbits_galE_mem_Psi_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_ce.Thm_Formalism_HC_HostAx_galE_mem_Psi_iff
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
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
private theorem prod_emb_eq_one {R : Ranks} (H : Formalism.BasicNotions.Host R) [Fintype R.Psi] (x : H.E)
    (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : ∏ τ : R.Psi, H.emb (τ : R.GG) x = 1 := by
  classical
  have := H.galois
  have : IsGalois H.K H.E := IsGalois.tower_top_of_isGalois ℚ _ _
  have h := Algebra.norm_eq_prod_automorphisms H.K x
  rw [H.der.norm_mu x hx, map_one] at h
  have h2 := congrArg H.φ₀ h
  rw [map_one, map_prod] at h2
  rw [h2]
  symm
  have hmem : ∀ σ : H.E ≃ₐ[H.K] H.E, H.gal (σ.restrictScalars ℚ) ∈ R.Psi := fun σ =>
    (H.galE_mem_Psi_iff _).2 (σ.commutes ⟨H.sqd, IntermediateField.mem_adjoin_simple_self ℚ _⟩)
  refine Fintype.prod_bijective (fun σ : H.E ≃ₐ[H.K] H.E => (⟨H.gal (σ.restrictScalars ℚ), hmem σ⟩ : R.Psi))
    ⟨fun σ τ hst => ?_, fun g => ?_⟩ _ _ fun σ => ?_
  · exact AlgEquiv.restrictScalars_injective ℚ (H.gal.injective (congrArg Subtype.val hst))
  · have hfix : H.gal.symm g.1 H.sqd = H.sqd :=
      (H.galE_mem_Psi_iff _).1 (by
        show H.gal (H.gal.symm g.1) ∈ _
        rw [MulEquiv.apply_symm_apply]; exact g.2)
    have hK : ∀ y : H.K, H.gal.symm g.1 (y : H.E) = y := by
      have hle : H.K ≤ IntermediateField.fixedField (Subgroup.zpowers (H.gal.symm g.1)) := by
        refine IntermediateField.adjoin_simple_le_iff.2 ?_
        rw [IntermediateField.mem_fixedField_iff]
        intro f hf
        exact (Subgroup.zpowers_le.2
          (show H.gal.symm g.1 ∈ MulAction.stabilizer (H.E ≃ₐ[ℚ] H.E) H.sqd from hfix)) hf
      intro y
      exact (IntermediateField.mem_fixedField_iff _ _).1 (hle y.2) _ (Subgroup.mem_zpowers _)
    refine ⟨AlgEquiv.ofRingEquiv (f := (H.gal.symm g.1).toRingEquiv) hK, Subtype.ext ?_⟩
    exact H.gal.apply_symm_apply g.1
  · show H.φ₀ (σ x) = H.φ₀ (H.gal.symm (H.gal (σ.restrictScalars ℚ)) x)
    rw [MulEquiv.symm_apply_apply]
    rfl
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkChi := by
  intro D _
  letI := D.host.cmStar

  have hnorm : ∀ (φ : D.host.E →+* ℂ) (z : unitary D.host.E), ‖φ (z : D.host.E)‖ = 1 := by
    intro φ z
    have h1 : φ (star (z : D.host.E)) * φ (z : D.host.E) = 1 := by
      rw [← map_mul, z.2.1, map_one]
    rw [host_star_emb D φ] at h1
    have h2 : ((Complex.normSq (φ (z : D.host.E)) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact h1
    have h3 : Complex.normSq (φ (z : D.host.E)) = 1 := by exact_mod_cast h2
    rw [Complex.normSq_eq_norm_sq] at h3
    have := norm_nonneg (φ (z : D.host.E))
    nlinarith

  let s : unitary D.host.E →* Submodule (𝓞 D.host.E) D.host.E :=
    { toFun := fun z => Submodule.span (𝓞 D.host.E) {(z : D.host.E)}
      map_one' := by
        change Submodule.span (𝓞 D.host.E) {(1 : D.host.E)} = 1
        rw [Submodule.one_eq_span]
      map_mul' := fun a b => by
        change Submodule.span (𝓞 D.host.E) {(a : D.host.E) * (b : D.host.E)} =
          Submodule.span (𝓞 D.host.E) {(a : D.host.E)} * Submodule.span (𝓞 D.host.E) {(b : D.host.E)}
        rw [Submodule.span_mul_span, Set.singleton_mul_singleton] }
  let ι : unitary D.host.E →* (Submodule (𝓞 D.host.E) D.host.E)ˣ := s.toHomUnits

  have hK : ∀ z : unitary D.host.E, ι z = 1 → ∃ m : ℕ, 0 < m ∧ (z : D.host.E) ^ m = 1 := by
    intro z hz
    have hs : Submodule.span (𝓞 D.host.E) {(z : D.host.E)} = 1 := by
      have := congrArg Units.val hz
      simpa [ι, s] using this
    have hmem : (z : D.host.E) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
      rw [← hs]; exact Submodule.subset_span rfl
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 hmem
    have hint : IsIntegral ℤ (z : D.host.E) := by
      rw [← hy]; exact RingOfIntegers.isIntegral_coe y
    obtain ⟨m, hm, hzm⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one D.host.E ℂ hint
      (fun φ => hnorm φ z)
    exact ⟨m, hm, hzm⟩

  let n : unitary D.host.E →* Circle :=
    { toFun := fun z => ⟨∏ τ : D.what₂.Tau, (embT D τ (z : D.host.E))⁻¹, by
        change _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_prod]
        exact Finset.prod_eq_one fun τ _ => by rw [norm_inv, hnorm _ z, inv_one]⟩
      map_one' := by
        apply Circle.ext
        simp
      map_mul' := fun a b => by
        apply Circle.ext
        change (∏ τ : D.what₂.Tau, (embT D τ ((a * b : unitary D.host.E) : D.host.E))⁻¹) =
          (∏ τ : D.what₂.Tau, (embT D τ (a : D.host.E))⁻¹) * ∏ τ : D.what₂.Tau, (embT D τ (b : D.host.E))⁻¹
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ => ?_
        rw [Submonoid.coe_mul, map_mul, mul_inv] }
  have hn : ∀ z : unitary D.host.E, ((n z : Circle) : ℂ) = ∏ τ : D.what₂.Tau, (embT D τ (z : D.host.E))⁻¹ :=
    fun z => rfl
  have hker : ι.ker ≤ n.ker := by
    intro z hz
    rw [MonoidHom.mem_ker] at hz ⊢
    apply Circle.ext
    rw [hn]
    letI : Fintype D.R.Psi := Fintype.ofEquiv _ D.eTau
    rw [Finset.prod_inv_distrib, Circle.coe_one, inv_eq_one,
      ← prod_emb_eq_one D.host (z : D.host.E) (hK z hz)]
    exact Fintype.prod_equiv D.eTau _ _ fun τ => rfl
  obtain ⟨h, hh⟩ := circle_extend' (QuotientGroup.kerLift ι) (QuotientGroup.kerLift_injective ι)
    (QuotientGroup.lift ι.ker n hker)
  refine ⟨fun 𝔞 => if hu : IsUnit 𝔞 then ((h hu.unit : Circle) : ℂ) else 0, ?_, ?_⟩
  · intro 𝔞 𝔟 ha hb
    obtain ⟨𝔞', -, ha'⟩ := ha
    obtain ⟨𝔟', -, hb'⟩ := hb
    have hua : IsUnit 𝔞 := isUnit_iff_exists_inv.2 ⟨_, ha'⟩
    have hub : IsUnit 𝔟 := isUnit_iff_exists_inv.2 ⟨_, hb'⟩
    have hu : IsUnit (𝔞 * 𝔟) := hua.mul hub
    have hunit : hu.unit = hua.unit * hub.unit := Units.ext rfl
    simp only [dif_pos hu, dif_pos hua, dif_pos hub, hunit, map_mul, Circle.coe_mul]
  · intro z
    have hu : IsUnit (Submodule.span (𝓞 D.host.E) {(z : D.host.E)}) := (ι z).isUnit
    have hunit : hu.unit = ι z := Units.ext rfl
    simp only [dif_pos hu, hunit]
    have := hh (QuotientGroup.mk z)
    rw [QuotientGroup.kerLift_mk, QuotientGroup.lift_mk] at this
    rw [this, hn]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
