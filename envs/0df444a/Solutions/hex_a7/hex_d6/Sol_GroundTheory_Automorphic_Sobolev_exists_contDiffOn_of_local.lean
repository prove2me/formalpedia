-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_contDiffOn_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:37.455592+00:00
-- url     : https://prove2.me/submissions/ca9222a3-1c19-4551-bd67-f4ba0fa3a4b9

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_f9.hex_b5.Thm_GroundTheory_Automorphic_Sobolev_eqOn_of_integral_smul_eq
import Theorems.hex_3c.hex_70.Thm_GroundTheory_Automorphic_Sobolev_eq_zero_of_local
import Theorems.hex_73.hex_4a.Thm_GroundTheory_Automorphic_Sobolev_integrable_smul_of_tsupport_subset
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Λ : 𝓢(E, ℂ) → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hadd : ∀ φ ψ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → Λ (φ + ψ) = Λ φ + Λ ψ)
    (h : ∀ x ∈ Ω, ∃ W : Set E, ∃ G : E → ℂ, IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ ContDiff ℝ ∞ G ∧
      ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ W → Λ φ = ∫ y, φ y • G y) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω →
      Λ φ = ∫ x, φ x • g x := by
  choose! W G hWo hxW hWΩ hG hrep using h
  have hcons : ∀ x ∈ Ω, ∀ y ∈ Ω, Set.EqOn (G x) (G y) (W x ∩ W y) := by
    intro x hx y hy
    refine eqOn_of_integral_smul_eq (hG x hx).continuous (hG y hy).continuous
      ((hWo x hx).inter (hWo y hy)) fun φ hφc hφ ↦ ?_
    rw [← hrep x hx φ hφc (hφ.trans Set.inter_subset_left),
      hrep y hy φ hφc (hφ.trans Set.inter_subset_right)]
  set g : E → ℂ := fun y ↦ G y y
  have hgW : ∀ x ∈ Ω, Set.EqOn g (G x) (W x) := by
    intro x hx y hy
    exact (hcons x hx y (hWΩ x hx hy) ⟨hy, hxW y (hWΩ x hx hy)⟩).symm
  have hgsmooth : ContDiffOn ℝ ∞ g Ω := by
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ⟨W x, hWo x hx, hxW x hx, ?_⟩
    exact ((hG x hx).contDiffOn.mono Set.inter_subset_right).congr fun y hy ↦ hgW x hx hy.2
  refine ⟨g, hgsmooth, fun φ hφc hφΩ ↦ ?_⟩
  set Λ' : 𝓢(E, ℂ) → ℂ := fun ψ ↦ Λ ψ - ∫ y, ψ y • g y
  have hcs : ∀ ψ : 𝓢(E, ℂ), tsupport ψ ⊆ tsupport φ → HasCompactSupport ψ := fun ψ hψ ↦
    IsCompact.of_isClosed_subset hφc.isCompact (isClosed_tsupport _) hψ
  have key : Λ' φ = 0 := by
    refine eq_zero_of_local (V := W) hφc.isCompact
      (fun x hx ↦ (hWo x (hφΩ hx)).mem_nhds (hxW x (hφΩ hx))) (fun x hx ψ hψ hψK ↦ ?_)
      (fun ψ β hψ ↦ ?_) subset_rfl
    · have hxΩ := hφΩ hx
      simp only [Λ', sub_eq_zero]
      rw [hrep x hxΩ ψ (hcs ψ hψK) hψ]
      congr 1; ext y
      by_cases hy : ψ y = 0
      · rw [hy, zero_smul, zero_smul]
      · rw [hgW x hxΩ (hψ (subset_tsupport _ hy))]
    · have h1 : tsupport (SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ : E → ℂ) ⊆ tsupport ψ := by
        rw [SchwartzMap.smulLeftCLM_apply β.hasTemperateGrowth]
        exact tsupport_smul_subset_right (β : E → ℂ) (ψ : E → ℂ)
      obtain ⟨a, ha⟩ : ∃ a : 𝓢(E, ℂ), a = SchwartzMap.smulLeftCLM ℂ (β : E → ℂ) ψ := ⟨_, rfl⟩
      rw [← ha] at h1 ⊢
      obtain ⟨b, hb⟩ : ∃ b : 𝓢(E, ℂ), b = ψ - a := ⟨_, rfl⟩
      rw [← hb]
      have hab : a + b = ψ := by rw [hb]; abel
      have h2 : tsupport (b : E → ℂ) ⊆ tsupport ψ := by
        refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
        by_contra hy'
        apply hy
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy'
        have ha0 : a y = 0 := by
          rw [ha, SchwartzMap.smulLeftCLM_apply_apply β.hasTemperateGrowth, this, smul_zero]
        rw [hb, sub_apply, this, ha0, sub_zero]
      have hi : ∀ χ : 𝓢(E, ℂ), tsupport χ ⊆ tsupport ψ → Integrable (fun y ↦ χ y • g y) :=
        fun χ hχ ↦ integrable_smul_of_tsupport_subset hΩ hgsmooth.continuousOn
          (hcs χ (hχ.trans hψ)) (hχ.trans (hψ.trans hφΩ))
      have hΛ : Λ ψ = Λ a + Λ b := by
        rw [← hab]
        exact hadd a b (hcs _ (h1.trans hψ)) (h1.trans (hψ.trans hφΩ)) (hcs _ (h2.trans hψ))
          (h2.trans (hψ.trans hφΩ))
      have hI : ∫ y, ψ y • g y = (∫ y, a y • g y) + ∫ y, b y • g y := by
        rw [← integral_add (hi _ h1) (hi _ h2)]
        congr 1; ext y; rw [← hab, add_apply, add_smul]
      show Λ ψ - ∫ y, ψ y • g y = (Λ a - ∫ y, a y • g y) + (Λ b - ∫ y, b y • g y)
      rw [hΛ, hI]; ring
  simp only [Λ', sub_eq_zero] at key
  exact key
end GroundTheory.Automorphic.Sobolev
