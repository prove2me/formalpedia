-- Prove2me | solution 1 for GlobalTheory.OLinearCompare.val_pull_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:33.394501+00:00
-- url     : https://prove2.me/submissions/545c9e74-5f9f-4554-aea0-6743488a0d2f

import Mathlib
import Definitions.hex_f2.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegOUnif
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_OLinearMaps
import Definitions.hex_e3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordEndRatioDescends
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_a3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearIffIsOLinear
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OLinearCompare
open GlobalTheory.IndefiniteRowSideFullHecke.OLinearMaps GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.OLinearCompare
theorem _root_.solution {b b' : D.P.A ⟶ D.P.A}
    (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A b' b) rosatiε)) (χ : D.X)
    {T Z : Over (Spec (CommRingCat.of R))} (p : T ⟶ D.P.A) (x : Z ⟶ T) {z : Z.left} {J}
    (hJ : Good D.P.L z J) :
    val (LB.pullGen D.P.L _ _ u (lift (toUnit T ≫ D.c χ) p).left) x.left z J =
      val₂ u z J (toUnit Z ≫ D.c χ) (x ≫ p) := by
  rw [val_pull hJ, ← Over.comp_left, comp_lift, comp_toUnit_assoc]; rfl
end GlobalTheory.OLinearCompare
