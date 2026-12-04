-- Prove2me | solution 1 for GlobalTheory.FlagTan.IsTanFrame.isDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:16:38.424688+00:00
-- url     : https://prove2.me/submissions/809de9be-9bc6-440c-a270-24e77b9a9ab1

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_e4.hex_dd.Thm_GlobalTheory_FlagTan_IsVert_isDef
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
namespace IsTanFrame
theorem _root_.solution {Φ : Finset (E →+* ℂ)} {y : FrPt Xo c K} {v : TIx Dw Φ → FrPt Xo c (DualNumber K)}
    (h : IsTanFrame Φ y v) : ∀ k, IsDef y (v k)
  | .inl k => (h.1 k).1
  | .inr k => (h.2 k).isDef
end IsTanFrame
end GlobalTheory.FlagTan
