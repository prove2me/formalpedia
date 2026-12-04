-- Prove2me | solution 1 for HeightCancellation.G.tri_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:53.544125+00:00
-- url     : https://prove2.me/submissions/2f1e8d2e-d310-473f-a360-280347a77642

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_56.hex_ae.Thm_HeightCancellation_G_blk_apply
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {R : Type} [CommRing R] {p q : ℕ}
namespace HeightCancellation.G
theorem _root_.solution {a : Matrix (Fin q) (Fin q) R} {b : Matrix (Fin p) (Fin p) R} (ha : a.BlockTriangular id)
    (hb : b.BlockTriangular id) : (blk a b).BlockTriangular id := by
  intro s t h
  obtain ⟨s, rfl⟩ := (blockEquiv p q).surjective s
  obtain ⟨t, rfl⟩ := (blockEquiv p q).surjective t
  rw [blk_apply]
  rcases s with s | s <;> rcases t with t | t
  · exact ha (show (t : ℕ) < s from h)
  · rfl
  · rfl
  · exact hb (show (t : ℕ) < s from Nat.lt_of_add_lt_add_left (show q + (t : ℕ) < q + s from h))
end HeightCancellation.G
