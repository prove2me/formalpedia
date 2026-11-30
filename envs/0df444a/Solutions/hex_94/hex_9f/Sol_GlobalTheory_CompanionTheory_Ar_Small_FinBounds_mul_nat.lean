-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.FinBounds.mul_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:53.614454+00:00
-- url     : https://prove2.me/submissions/908d9253-4808-4939-bbea-b14a5d58ce4b

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
namespace FinBounds
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {I : Type} [Fintype I] {w : I → Ω} {a₁ a' aτ aσ : K → ℤ} {τ σ : Ω}
    {q m₁ m₂ : ℕ} {u : MRing ι} {p : ℕ} [Fact p.Prime] {e a b : ℝ}
    (h : FinBounds y w a₁ a' aτ aσ τ σ q m₁ m₂ u p e a b) (t : ℕ) :
    FinBounds y w a₁ a' aτ aσ τ σ (q * t) (m₁ * t) (m₂ * t) u p e a b := by
  unfold GlobalTheory.CompanionTheory.Ar.Small.FinBounds at h ⊢
  intro z hz hu
  obtain ⟨r₁, r', rτ, rσ, E, φ, h1, h2, h3, h4, heq, rest⟩ := h z hz hu
  refine ⟨r₁, r', rτ, rσ, E, φ, h1, h2, h3, h4, ?_, rest⟩
  rw [pow_mul, pow_mul, pow_mul, pow_mul, heq, mul_pow, mul_pow]
end FinBounds
end GlobalTheory.CompanionTheory.Ar.Small
