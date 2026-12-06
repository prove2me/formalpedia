-- Prove2me | solution 2 for GlobalTheory.FieldPair.RingEquivTransport.disc_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:25:27.473949+00:00
-- url     : https://prove2.me/submissions/3f5bdb03-5a38-4cbd-a7f3-7e2a49daab7a

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_b1.hex_84.Thm_GlobalTheory_FieldPair_RingEquivTransport_formOrd_place
import Theorems.hex_db.hex_ed.Thm_GlobalTheory_FieldPair_RingEquivTransport_ordQ_place
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
namespace GlobalTheory.FieldPair.RingEquivTransport
theorem _root_.solution (E : Place c) {n : ℕ} (η : Forms c n) (φ : K →₀ ℚ) :
    (place e he E).disc (TopForm.formMap n e.toRingHom (RingHom.ext he) η) (Finsupp.mapDomain e φ) =
      E.disc η φ := by
  rw [Place.disc, Place.disc, formOrd_place, ordQ_place]
end GlobalTheory.FieldPair.RingEquivTransport
