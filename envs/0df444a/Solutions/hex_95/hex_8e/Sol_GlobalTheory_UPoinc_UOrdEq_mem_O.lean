-- Prove2me | solution 1 for GlobalTheory.UPoinc.UOrdEq.mem_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:12.032781+00:00
-- url     : https://prove2.me/submissions/332101a6-afbc-4041-8641-0d55032b30ae

import Mathlib
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRatPointOfFiniteType
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Theorems.hex_d7.hex_e6.Thm_GlobalTheory_UPoinc_UOrdEq_val_ne_zero
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ZH_RatModel_val_of_notMem
import Theorems.hex_3f.hex_28.Thm_GlobalTheory_ZH_Regular_val_ne_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] (M : RatModel o' Ω)
variable {M} {T : UTrait Xo c} {ξ : Sp T.V ⟶ M.Z} {x y : Ω} {a b : ℕ}
namespace GlobalTheory.UPoinc
namespace UOrdEq
theorem _root_.solution (h : UOrdEq M T ξ x a) :
    x ∈ M.O ((jK T.V ≫ ξ) (IsLocalRing.closedPoint (FractionRing T.V))) := by
  by_contra hx
  exact h.val_ne_zero (RatModel.val_of_notMem _ hx)
end UOrdEq
end GlobalTheory.UPoinc
