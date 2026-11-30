-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.prod_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:21:59.201115+00:00
-- url     : https://prove2.me/submissions/1839dac0-afc0-4e30-854b-26d2e80e95d1

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
omit [IsCommMonObj A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (N : ℕ) {T : Over S} (y : T ⟶ A) {U : Type} [CommGroup U] (h : (T.left ⟶ A.left) → U) :
    ∏ i, h (y.left ≫ (![𝟙 A.left, (mulA A N).left] : Fin 2 → _) i) ^ (![(N : ℤ) ^ 2, -1] : Fin 2 → ℤ) i =
      h y.left ^ (N ^ 2) * (h (y ^ N).left)⁻¹ := by
  have e : y.left ≫ (mulA A N).left = (y ^ N).left := by
    rw [← Over.comp_left, mulA, comp_pow, Category.comp_id]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Category.comp_id, e, zpow_neg,
    zpow_one]
  norm_cast
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
