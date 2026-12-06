-- Prove2me | solution 2 for GlobalTheory.T.exists_chart_pulledBack_function_ne_zero_of_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:43.964017+00:00
-- url     : https://prove2.me/submissions/8dcd7048-f291-4619-9b78-33ae6486a386

import Mathlib
import Definitions.hex_78.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValue
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Theorems.hex_f2.hex_cf.Thm_GlobalTheory_HeckeEx_exists_appLE_ne_zero_of_sv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {T Ω : Type} [CommRing T] [Field Ω] {x : Sp T ⟶ Xo.X} {k : ℤ} (w : Sp Ω ⟶ Gx x) (t₀ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (Over.mk x))) (z : Sp Ω) (J : (Sp Ω ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι), Good Xo.univ.t.PP.L z J → sv Xo.univ.t.G Xo.univ.t.PP t₀ w z J ≠ 0 → ∃ (i : (LPow Xo.univ.t.G Xo.univ.t.PP.L k (Over.mk x)).ι) (hi : ⊤ ≤ w ⁻¹ᵁ (LPow Xo.univ.t.G Xo.univ.t.PP.L k (Over.mk x)).U i), (w.appLE _ ⊤ hi).hom (t₀.f i) ≠ 0 := by
  first | exact @GlobalTheory.HeckeEx.exists_appLE_ne_zero_of_sv_ne_zero | exact GlobalTheory.HeckeEx.exists_appLE_ne_zero_of_sv_ne_zero | (intros; apply GlobalTheory.HeckeEx.exists_appLE_ne_zero_of_sv_ne_zero <;> assumption)
end _root_.GlobalTheory.T
