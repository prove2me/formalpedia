-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocVal.mem_locRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:50:12.59332+00:00
-- url     : https://prove2.me/submissions/f3bba4af-3d3f-4eae-9577-b49df273b441

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}
namespace GlobalTheory.CompanionTheory.Ar.LocVal
theorem _root_.solution {a : Ω} {v : ℂ} (h : IsVal y w a v) : a ∈ locRing y w := ⟨v, h⟩
end GlobalTheory.CompanionTheory.Ar.LocVal
