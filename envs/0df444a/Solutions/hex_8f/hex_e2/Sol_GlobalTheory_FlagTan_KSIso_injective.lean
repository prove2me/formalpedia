-- Prove2me | solution 1 for GlobalTheory.FlagTan.KSIso.injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:17:35.191899+00:00
-- url     : https://prove2.me/submissions/d8446125-3170-472e-9ff8-84d85d935d1a

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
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
open DeRham Cris
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀]
namespace GlobalTheory.FlagTan
namespace KSIso
theorem _root_.solution {Φ : Finset (E →+* ℂ)} {y : FrPt Xo c K} (h : KSIso Φ y) {x' x'' : Sp (DualNumber K) ⟶ Xo.X}
    (hx : IsTanX y x') (hx' : IsTanX y x'') {M : HIx Dw Φ → K} (k : IsKS Φ y x' M) (k' : IsKS Φ y x'' M) :
    x' = x'' := by
  obtain ⟨X, -, -, h⟩ := h
  rw [((h x' hx).2 M).1 k, ((h x'' hx').2 M).1 k']
end KSIso
end GlobalTheory.FlagTan
