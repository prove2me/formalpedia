-- Prove2me | solution 1 for GlobalTheory.TorsorUnit.toHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T21:34:04.139878+00:00
-- url     : https://prove2.me/submissions/8583436f-de5f-4e40-8a6d-0f4ab0c90e34

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLocalUnitOfWeight
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_SplitTorusPoints_coord_single
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TorsorUnit
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
open SplitTorusPoints
namespace GlobalTheory.TorsorUnit
theorem _root_.solution {Z Z' : Over S} (f : Z' ⟶ Z) (t : Z ⟶ splitTorus S X) :
    toHom (f ≫ t) = (Units.map f.left.appTop.hom.toMonoidHom).comp (toHom t) := by
  ext x
  change (toHom (f ≫ t) (Multiplicative.ofAdd x)).val =
    f.left.appTop.hom (toHom t (Multiplicative.ofAdd x)).val
  rw [toHom_val, toHom_val, coord_single, coord_single, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl
end GlobalTheory.TorsorUnit
