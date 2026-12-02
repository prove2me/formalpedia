-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames.conj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:30:41.613155+00:00
-- url     : https://prove2.me/submissions/9e86d92d-3492-454a-ae39-ae6bfddaf27f

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_e9.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpanStandardBasisEigenspace
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames
variable {E : Type} [Field E] [NumberField E] {Ψ : Type} {j j' g : ℕ}
omit [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames
theorem _root_.solution (σ : Ψ → (𝓞 E →+* ℂ)) (h : IsCMFam σ) (τ τ' : Ψ) : σ τ' ≠ (starRingEnd ℂ).comp (σ τ) :=
  fun hc => ((h.2 (σ τ)).1 ⟨τ, rfl⟩) ⟨τ', hc⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames
