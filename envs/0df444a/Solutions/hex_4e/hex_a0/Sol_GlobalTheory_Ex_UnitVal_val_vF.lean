-- Prove2me | solution 1 for GlobalTheory.Ex.UnitVal.val_vF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:02.15713+00:00
-- url     : https://prove2.me/submissions/23ab7ceb-04e8-4c06-afca-b7644930d35e

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
import Theorems.hex_a5.hex_22.Thm_GlobalTheory_Ex_UnitVal_val_valF_unit
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_Ex_UnitVal_wchart_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [Field C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C} {s : Sp S ⟶ Sp R}
namespace GlobalTheory.Ex.UnitVal
theorem _root_.solution (hν : ν.Integral S) (hs : spMap S.subtype ≫ s = (TF (R := R) C).hom)
    {Y : Scheme.{0}} {K : Type} [Fintype K] {φ : K → (Y ⟶ D.P.A.left)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb D.P.L φ ε))
    (r : Sp S ⟶ Y) (h : ∀ k, r ≫ φ k ≫ D.P.A.hom = s) {r' : Sp C ⟶ Y} (e : spMap S.subtype ≫ r = r') :
    S.valuation (vF t r' ν.J) = 1 := by
  subst e
  exact val_valF_unit r _ (wchart_int hν hs φ r h) _ (Units.isUnit _)
end GlobalTheory.Ex.UnitVal
