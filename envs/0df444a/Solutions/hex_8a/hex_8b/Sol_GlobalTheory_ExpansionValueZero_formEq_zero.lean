-- Prove2me | solution 1 for GlobalTheory.ExpansionValueZero.formEq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:33.179853+00:00
-- url     : https://prove2.me/submissions/8f7ec6b0-943a-44ec-8d51-e0f3c351f2bf

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.ExpansionValueZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R)
namespace GlobalTheory.ExpansionValueZero
theorem _root_.solution (D : DegPre R) (k : ℕ) (α : D.X) :
    FormEq (fun i => eSec D.P.A ≫ D.famφB α i) (DegPre.famε k) (fun _ : PUnit => eSec D.P.A)
      (fun _ => (k : ℤ) * 1) := by
  intro U _ f
  have a₀ : eSec D.P.A ≫ D.famφB α 0 = eSec D.P.A := Category.comp_id _
  have a₁ : eSec D.P.A ≫ D.famφB α 1 = eSec D.P.A ≫ D.famφB α 2 := by
    have : η[D.P.A] ≫ ((𝟙 D.P.A) * (toUnit _ ≫ D.c α)) = η[D.P.A] ≫ (toUnit _ ≫ D.c α) := by
      rw [MonObj.comp_mul, Category.comp_id]
      have : η[D.P.A] = (1 : 𝟙_ _ ⟶ D.P.A) := by simp [Hom.one_def]
      rw [this, _root_.one_mul]
    exact congrArg (fun z => z.left) this
  have a₃ : eSec D.P.A ≫ D.famφB α 3 = eSec D.P.A := by
    have : η[D.P.A] ≫ (toUnit D.P.A ≫ η[D.P.A]) = η[D.P.A] := by
      rw [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]
    exact congrArg (fun z => z.left) this
  rw [Fin.prod_univ_four, Fintype.prod_unique]
  simp only [a₀, a₁, a₃]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, DegPre.famε, Matrix.cons_val]
  module
end GlobalTheory.ExpansionValueZero
