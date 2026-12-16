-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.coordAt_const_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:36:41.827554+00:00
-- url     : https://prove2.me/submissions/b8d691b8-16d4-43c4-860e-4e8da945d50e

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier
open GlobalTheory.ShFam.Descent GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
variable {Y}
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution {k : Type} [Field k] [Algebra c.F k] {P : FrPt Xo c k} {n : Letter Dw → ℤ} {σ : Y.Y.Fn}
    {a : k} {b : c.F} (hb : b ≠ 0) :
    CoordAt Y P n (constF e Y.Y b * σ) a ↔ CoordAt Y P n σ (algebraMap c.F k b⁻¹ * a) := by
  constructor
  · intro h
    have := h.const_mul b⁻¹
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at this
  · intro h
    have := h.const_mul b
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul] at this
end GlobalTheory.ShFam.Pad
