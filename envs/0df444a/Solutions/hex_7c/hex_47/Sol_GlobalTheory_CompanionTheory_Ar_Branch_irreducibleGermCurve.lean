-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Branch.irreducibleGermCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:31:47.824986+00:00
-- url     : https://prove2.me/submissions/56dd2981-a4af-417d-ba21-18579d4694db

import Mathlib
import Definitions.hex_58.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalRiemannExtensionLocal
import Definitions.hex_e2.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalUniversalDenominator
import Definitions.hex_6a.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalBoundedQuotient
import Definitions.hex_d0.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalLocallyIrreducible
import Definitions.hex_f9.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIrreducibleGermCurve
import Definitions.hex_e9.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCentredDiscCoverCurve
import Definitions.hex_c1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalRiemannExtensionLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Branch
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets MvPolynomial Topology Filter Metric
namespace GlobalTheory.CompanionTheory.Ar.Branch
theorem _root_.solution
    (hslice : ∀ (σ : Type) [Fintype σ] (X : Set (σ → ℂ)) (w : σ → ℂ), IsAnalyticNear X w →
      GermIrreducibleAt X w → AccPt w (𝓟 X) →
      ∃ (Y W : Set (σ → ℂ)) (A : (σ → ℂ) →L[ℂ] (Fin 1 → ℂ)), W ∈ 𝓝 w ∧ Y ∩ W ⊆ X ∧
        IsAnalyticNear Y w ∧ GermIrreducibleAt Y w ∧ (∃ W' ∈ 𝓝 w, ∀ x ∈ Y ∩ W', A x = A w → x = w) ∧
        ∀ h : (Fin 1 → ℂ) → ℂ, AnalyticAt ℂ h (A w) → (∀ᶠ z in 𝓝 w, z ∈ Y → h (A z) = 0) →
          ∀ᶠ y in 𝓝 (A w), h y = 0)
    (hdisc : ∀ (σ : Type) [Fintype σ] (Y : Set (σ → ℂ)) (w : σ → ℂ)
      (A : (σ → ℂ) →L[ℂ] (Fin 1 → ℂ)), IsAnalyticNear Y w → GermIrreducibleAt Y w →
      (∃ W' ∈ 𝓝 w, ∀ x ∈ Y ∩ W', A x = A w → x = w) →
      (∀ h : (Fin 1 → ℂ) → ℂ, AnalyticAt ℂ h (A w) → (∀ᶠ z in 𝓝 w, z ∈ Y → h (A z) = 0) →
          ∀ᶠ y in 𝓝 (A w), h y = 0) →
      ∃ (Y' : Set (σ → ℂ)) (p : (σ → ℂ) →L[ℂ] ℂ) (ρ : ℝ) (N : ℕ), Y' ⊆ Y ∧ IsCentredDiscCover Y' w p ρ N)
    (hCv : CentredDiscCoverCurve.Statement) : IrreducibleGermCurve.Statement := by
  intro σ _ X w hX hirr hacc
  obtain ⟨Y, W, A, hW, hYX, hYa, hYi, hiso, hdom⟩ := hslice σ X w hX hirr hacc
  obtain ⟨Y', p, ρ, N, hY'Y, hcov⟩ := hdisc σ Y w A hYa hYi hiso hdom
  obtain ⟨r, hr, γ, hγd, hγi, hγ0, hγY⟩ := hCv σ Y' w p ρ N hcov
  have hcont : ContinuousAt γ 0 := hγd.continuousOn.continuousAt (ball_mem_nhds 0 hr)
  have hpre : γ ⁻¹' W ∈ 𝓝 (0 : ℂ) := hcont.preimage_mem_nhds (by rw [hγ0]; exact hW)
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hpre (ball_mem_nhds (0 : ℂ) hr))
  have hle : ball (0 : ℂ) r' ⊆ ball 0 r := fun t ht => (hsub ht).2
  exact ⟨r', hr', γ, hγd.mono hle, hγi.mono hle, hγ0,
    fun t ht => hYX ⟨hY'Y (hγY (hle ht)), (hsub ht).1⟩⟩
end GlobalTheory.CompanionTheory.Ar.Branch
