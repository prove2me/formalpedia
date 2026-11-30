-- Prove2me | solution 1 for GlobalTheory.Ex.UnitVal.chart_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:08.114016+00:00
-- url     : https://prove2.me/submissions/5d888f79-fc22-4ad5-b061-2babb10dbbfe

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
import Theorems.hex_10.hex_47.Thm_GlobalTheory_Ex_UnitVal_base_ext
import Theorems.hex_18.hex_f8.Thm_GlobalTheory_Ex_UnitVal_isDominant_sub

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
theorem _root_.solution (hν : ν.Integral S) (hs : spMap S.subtype ≫ s = (TF (R := R) C).hom) (y : Sp S ⟶ D.P.A.left)
    (hy : y ≫ D.P.A.hom = s) : ⊤ ≤ y ⁻¹ᵁ D.P.L.U (ν.J (spMap S.subtype ≫ y)) := by
  obtain ⟨x₀, e, h⟩ := hν (Over.homMk (spMap S.subtype ≫ y) (by rw [Category.assoc, hy, hs]))
  have := D.P.isAb.proper
  have := isDominant_sub (S := S)
  have e' : spMap S.subtype ≫ x₀ = spMap S.subtype ≫ y := e
  obtain rfl : x₀ = y := ext_of_isDominant_of_isSeparated D.P.A.hom
    (base_ext (by rw [← Category.assoc, e', Category.assoc])) _ e'
  exact h
end GlobalTheory.Ex.UnitVal
