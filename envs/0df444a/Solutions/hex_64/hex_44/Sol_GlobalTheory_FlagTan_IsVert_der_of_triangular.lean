-- Prove2me | solution 1 for GlobalTheory.FlagTan.IsVert.der_of_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:51.637575+00:00
-- url     : https://prove2.me/submissions/86e9a545-73db-485f-af50-17be4450175e

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_7a.hex_2d.Thm_GlobalTheory_FlagTan_IsVert_der_eq_weight
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀]
namespace GlobalTheory.FlagTan
namespace IsVert
theorem _root_.solution {y : FrPt Xo c K} {N : FIx Dw → K} {v : FrPt Xo c (DualNumber K)}
    (h : IsVert y N v) (hN : ∀ σ i j, i < j → N (some ⟨σ, i, j⟩) = 0) (φ : K₀ →ₐ[c.F] K) (e : Ix Dw → ℤ) :
    ∃ a : K, ∀ s ∈ secK Xo c K₀ e, der φ v s = a * val φ y s :=
  ⟨_, fun _ hs => h.der_eq_weight hN φ hs⟩
end IsVert
end GlobalTheory.FlagTan
