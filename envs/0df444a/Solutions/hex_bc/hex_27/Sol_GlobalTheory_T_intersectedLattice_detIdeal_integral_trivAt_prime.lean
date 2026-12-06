-- Prove2me | solution 1 for GlobalTheory.T.intersectedLattice_detIdeal_integral_trivAt_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:03.268298+00:00
-- url     : https://prove2.me/submissions/724cea26-d995-4010-8019-3dcc3a2b18d6

import Mathlib
import Definitions.hex_2c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectedLatticeDetIdealIntegralTrivAtPrime
import Mathlib
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Definitions.hex_f6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectedLatticeDetIdealIntegralTrivAtPrimeStatement
import Theorems.hex_1c.hex_2c.Thm_GlobalTheory_LatticeIndex_intersected_trivAt_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (n : ℕ) (Λ : GenLat E n) (ℓ : ℕ), ℓ.Prime → Λ.TrivAt ℓ → ∀ la : HeightOneSpectrum (𝓞 c.F), (ℓ : 𝓞 c.F) ∈ la.asIdeal → ∀ s : c.F, Submodule.span (𝓞 c.F) {s} * ∏ τ : E →+* ℂ, idealAt c Λ.Ln τ ^ Dw.mult τ ≤ ∏ τ : E →+* ℂ, idealAt c Λ.La τ ^ Dw.mult τ → la.valuation c.F s ≤ 1 := by
  first | exact @GlobalTheory.LatticeIndex.intersected_trivAt_integral | exact GlobalTheory.LatticeIndex.intersected_trivAt_integral | (intros; apply GlobalTheory.LatticeIndex.intersected_trivAt_integral <;> assumption)
end _root_.GlobalTheory.T
