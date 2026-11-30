-- Prove2me | solution 1 for GlobalTheory.SepPoints.associated_sval_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:26.205805+00:00
-- url     : https://prove2.me/submissions/f0a33df9-2f35-4e5a-9b8c-12968cc86e82

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution {X Y Z Z' : Scheme.{0}} {M : LB X} {K : Type} [Fintype K]
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} (s : LB.Sec (LB.LinComb M φ ε)) (r : Z ⟶ Y) (ρ : Z' ⟶ Z) (z : Z')
    {J : (Z ⟶ X) → M.ι} {J' : (Z' ⟶ X) → M.ι} (hJ : Good M (ρ z) J) (hJ' : Good M z J') :
    Associated (sval s (ρ ≫ r) z J') ((ρ.stalkMap z).hom (sval s r (ρ z) J)) := by
  have hm := hJ.mem φ r
  have e : gs (ρ ≫ r) z _ (s.f fun k => J (r ≫ φ k)) = (ρ.stalkMap z).hom (sval s r (ρ z) J) :=
    (gs_pull ρ r z _ hm _).symm.trans ((gs_stalkMap ρ z _ hm _).trans (congrArg _
      ((gs_pull (𝟙 Z) r (ρ z) _ hm _).trans (by rw [Category.id_comp]; rfl))))
  have e' := sec_trans s (ρ ≫ r) z (hJ'.mem φ (ρ ≫ r)) hm
  exact (Associated.of_eq (e'.trans (congrArg _ e))).trans
    (associated_unit_mul_left _ _ (Units.isUnit _))
end GlobalTheory.SepPoints
