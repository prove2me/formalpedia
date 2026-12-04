-- Prove2me | solution 1 for GlobalTheory.FlagTan.mult_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:10.119923+00:00
-- url     : https://prove2.me/submissions/8c56defe-8bd4-4452-bc15-3c4ab8f1539e

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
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
variable (Dw)
variable {Dw}
namespace GlobalTheory.FlagTan
theorem _root_.solution (τ : E →+* ℂ) : (Dw.mult τ = Dw.p ∧ Dw.mult (conjEmb τ) = Dw.q) ∨
    (Dw.mult τ = Dw.q ∧ Dw.mult (conjEmb τ) = Dw.p) := by
  by_cases h : τ (H.rt : E) = H.rt0
  · exact .inl ⟨if_pos h, if_neg (conj_not_mem ⟨τ, h⟩)⟩
  · exact .inr ⟨if_neg h, if_pos (conj_mem h)⟩
end GlobalTheory.FlagTan
