-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.isPrimeOf_ring_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:06:00.267484+00:00
-- url     : https://prove2.me/submissions/071b4176-7470-4a5a-9736-bbdd7dc0a87f

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_df.hex_f5.Thm_GlobalTheory_FieldPair_Place_contains_ring_iff
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_FieldPair_Place_isPrimeOf_self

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
theorem _root_.solution (F : Place c) : F.IsPrimeOf E.ring.toSubring ↔ F = E :=
  ⟨fun h => (E.contains_ring_iff F).1 h.1, fun h => h ▸ F.isPrimeOf_self⟩
end GlobalTheory.FieldPair.Place
