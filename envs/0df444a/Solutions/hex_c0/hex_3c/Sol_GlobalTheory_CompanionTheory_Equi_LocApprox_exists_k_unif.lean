-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.LocApprox.exists_k_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:38.575315+00:00
-- url     : https://prove2.me/submissions/50ea545d-356c-4495-9f83-768ade948a08

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
import Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
import Theorems.hex_b4.hex_f5.Thm_GlobalTheory_CompanionTheory_Equi_LocApprox_small_box
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi.LocApprox
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (ι : Type) [Fintype ι]
    (ψ : (ι → Fv F v) → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ y c : ι → Fv F v, (∀ i, y i - c i ∈ ballV v k) → |ψ y - ψ c| ≤ δ := by
  have hu : UniformContinuous ψ := hc.uniformContinuous_of_continuous hψ
  have h1 : {p : (ι → Fv F v) × (ι → Fv F v) | dist (ψ p.1) (ψ p.2) < δ} ∈ uniformity (ι → Fv F v) :=
    hu (Metric.dist_mem_uniformity hδ)
  rw [uniformity_eq_comap_nhds_zero (ι → Fv F v)] at h1
  obtain ⟨U, hU, hsub⟩ := h1
  obtain ⟨k, hk⟩ := small_box v ι hU
  refine ⟨k, fun y c h => ?_⟩
  have h2 : (c, y) ∈ (fun x : (ι → Fv F v) × (ι → Fv F v) => x.2 - x.1) ⁻¹' U :=
    hk fun i _ => h i
  have h3 := hsub h2
  have h4 : dist (ψ c) (ψ y) < δ := h3
  rw [Real.dist_eq, abs_sub_comm] at h4
  exact h4.le
end GlobalTheory.CompanionTheory.Equi.LocApprox
