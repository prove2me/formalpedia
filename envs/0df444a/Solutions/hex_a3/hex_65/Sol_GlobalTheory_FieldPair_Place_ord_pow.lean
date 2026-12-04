-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.ord_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:46.02861+00:00
-- url     : https://prove2.me/submissions/a8a5134d-0131-43c2-a8c1-d598655cc8d0

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_FieldPair_Place_ord_zpow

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
theorem _root_.solution (f : K) (m : ℕ) : E.ord (f ^ m) = m * E.ord f := by
  rw [← zpow_natCast, ord_zpow]
end GlobalTheory.FieldPair.Place
