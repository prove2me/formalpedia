-- Prove2me | solution 1 for GlobalTheory.LocM.Tower.sec_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:17:21.211075+00:00
-- url     : https://prove2.me/submissions/97f9f8c3-31f0-4ed0-b990-38ed49213f8c

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem solution {S S' X : Scheme.{0}} {t : SAB H S} {t' : SAB H S'} {T : SAB H X} {r : S' ⟶ S} {j : S ⟶ X}
    (ν : SABMap t' t r) (m : SABMap t T j) (σ' : MonoidalCategory.tensorUnit _ ⟶ t'.G)
    (σ : MonoidalCategory.tensorUnit _ ⟶ t.G) (e : σ'.left ≫ ν.φ ≫ m.φ = r ≫ σ.left ≫ m.φ) :
    σ'.left ≫ ν.φ = r ≫ σ.left := by
  have h1 : σ'.left ≫ t'.G.hom = 𝟙 _ := by simpa using Over.w σ'
  have h2 : σ.left ≫ t.G.hom = 𝟙 _ := by simpa using Over.w σ
  have h3 : ν.φ ≫ t.G.hom = t'.G.hom ≫ r := ν.cart.1.w
  refine m.cart.1.hom_ext ?_ ?_
  · simpa [Category.assoc] using e
  · rw [Category.assoc, h3, ← Category.assoc, h1, Category.assoc, h2]; simp
