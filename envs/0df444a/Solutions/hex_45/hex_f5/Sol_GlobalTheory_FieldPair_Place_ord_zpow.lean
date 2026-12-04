-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.ord_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:04.50808+00:00
-- url     : https://prove2.me/submissions/c1b644af-1deb-4503-b4ec-e23e08ecfc13

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution (f : K) (m : ℤ) : E.ord (f ^ m) = m * E.ord f := by
  rw [ord, ord, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
end GlobalTheory.FieldPair.Place
