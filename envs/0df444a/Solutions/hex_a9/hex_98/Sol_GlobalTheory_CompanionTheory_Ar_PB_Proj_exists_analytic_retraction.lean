-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.exists_analytic_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:54.672245+00:00
-- url     : https://prove2.me/submissions/2e00ad4c-76aa-4f8e-90af-7708210e8661

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {a : (Fin D → ℂ) → E} {w₀ : Fin D → ℂ} (ha : AnalyticAt ℂ a w₀)
    (hker : (fderiv ℂ a w₀).ker = ⊥) :
    ∃ G : E → Fin D → ℂ, AnalyticAt ℂ G (a w₀) ∧ ∀ᶠ w in 𝓝 w₀, G (a w) = w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    ((fderiv ℂ a w₀ : (Fin D → ℂ) →L[ℂ] E) : (Fin D → ℂ) →ₗ[ℂ] E) (by simpa using hker)
  let L : E →L[ℂ] Fin D → ℂ := LinearMap.toContinuousLinearMap g
  have hf : AnalyticAt ℂ (L ∘ a) w₀ := L.analyticAt _ |>.comp ha
  have hcd : ContDiffAt ℂ ⊤ (L ∘ a) w₀ := hf.contDiffAt
  have hd : HasFDerivAt (L ∘ a)
      ((ContinuousLinearEquiv.refl ℂ (Fin D → ℂ) : (Fin D → ℂ) ≃L[ℂ] (Fin D → ℂ)) :
        (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)) w₀ := by
    have h1 := L.hasFDerivAt.comp w₀ ha.differentiableAt.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext1 v
    have := congrArg (fun T : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ) => T v) hg
    simpa [L] using this
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hcd.localInverse hd hn ∘ L, ?_, ?_⟩
  · have h1 := (hcd.to_localInverse hd hn).analyticAt
    exact AnalyticAt.comp (g := hcd.localInverse hd hn) (f := L) h1 (L.analyticAt _)
  · exact (hcd.hasStrictFDerivAt' hd hn).eventually_left_inverse
end GlobalTheory.CompanionTheory.Ar.PB.Proj
