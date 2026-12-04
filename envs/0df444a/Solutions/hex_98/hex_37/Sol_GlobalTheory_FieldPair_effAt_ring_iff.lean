-- Prove2me | solution 1 for GlobalTheory.FieldPair.effAt_ring_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:39:15.708167+00:00
-- url     : https://prove2.me/submissions/7b0f7817-e01d-480f-a89c-bb7a986cf494

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_FieldPair_Place_isPrimeOf_self
import Theorems.hex_bb.hex_cc.Thm_GlobalTheory_FieldPair_Place_isPrimeOf_ring_iff
import Theorems.hex_c5.hex_aa.Thm_GlobalTheory_FieldPair_EffAt_disc_le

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
variable {c : k →+* K} {n : ℕ} {R R' : Subring K} {η : Forms c n} {φ : K →₀ ℚ}
namespace GlobalTheory.FieldPair
theorem _root_.solution (E : Place c) (hη : η ≠ 0) (hφ : φ 0 = 0) :
    EffAt c n E.ring.toSubring η φ ↔ E.disc η φ ≤ 0 :=
  ⟨fun h => h.disc_le E.isPrimeOf_self,
    fun h => ⟨hη, hφ, fun F hF => (E.isPrimeOf_ring_iff F).1 hF ▸ h⟩⟩
end GlobalTheory.FieldPair
