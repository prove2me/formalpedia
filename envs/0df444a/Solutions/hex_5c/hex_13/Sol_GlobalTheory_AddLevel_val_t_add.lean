-- Prove2me | solution 1 for GlobalTheory.AddLevel.val_t_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:04:00.266573+00:00
-- url     : https://prove2.me/submissions/e757291d-94f7-4af4-83b2-7e62b5f9f348

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.AddLevel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {e : ℕ}
namespace GlobalTheory.AddLevel
theorem _root_.solution (g : GtCoord I D e G) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {z : T.left} {J}
    (hJ : Good D.P.L z J) (a b : D.X) (x : T ⟶ thickObj R I e G) :
    val (g.t (a + b)) x.left z J * @id (T.left.presheaf.stalk z)ˣ (cubV D.cub (T := (Over.map (thick R I e)).obj T) z J
      (cT D _ a) (cT D _ b) (toB g T x)) = val (g.t a) x.left z J * val (g.t b) x.left z J := by
  refine Eq.trans ?_ ((val_corr hJ (g.t_mul a b) x.left).trans (val_mul hJ _ _ _))
  refine Eq.trans ?_ (val_mul hJ _ _ _).symm
  refine congrArg (_ * ·) (Eq.trans ?_ (val_cub D.cub ((Over.map (thick R I e)).map x) hJ _ _ _).symm)
  have e₁ : ∀ c : D.X, (Over.map (thick R I e)).map x ≫ toUnit _ ≫ D.c c = cT D _ c := fun c => by
    rw [← Category.assoc, comp_toUnit]
  rw [e₁, e₁]
  rfl
end GlobalTheory.AddLevel
