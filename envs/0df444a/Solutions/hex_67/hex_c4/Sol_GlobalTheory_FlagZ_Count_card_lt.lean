-- Prove2me | solution 1 for GlobalTheory.FlagZ.Count.card_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:05:50.175588+00:00
-- url     : https://prove2.me/submissions/46266e61-3fc2-45c7-afbc-03402e6528aa

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Count
namespace GlobalTheory.FlagZ.Count
theorem _root_.solution (N : ℕ) : Nat.card {y : Fin N × Fin N // y.2 < y.1} = N * (N - 1) / 2 := by
  have h := Fintype.card_product_filter_lt (α := (Fin N)ᵒᵈ)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.choose_two_right]
  rw [Fintype.card_orderDual, Fintype.card_fin] at h
  exact h
end GlobalTheory.FlagZ.Count
