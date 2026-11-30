-- Prove2me | solution 1 for P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:43:23.977716+00:00
-- url     : https://prove2.me/submissions/bddd4128-4b4b-4921-bc7a-8795ad1f8955

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsSemiAbelianIsGt
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitOverOfHasArcData
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcSplit
open CoordToExt TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
variable {D} {R' : Type} [CommRing R'] [IsDomain R'] {D' : DegPre R'}
  {f : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)} {φ : D'.P.A.left ⟶ D.P.A.left}
namespace GlobalTheory.ArcSplit
theorem _root_.solution (h : IsGrpPullback D'.P.A D.P.A f φ) {y : D.X} {y' : D'.X}
    (hc : (D'.c y').left ≫ φ = f ≫ (D.c y).left) (k : Fin 4) :
    D'.Oφ (𝟙 _) y' k ≫ φ = φ ≫ D.Oφ (𝟙 _) y k := by
  let ρ := pushHom h D'.P.A
  have e₁ : ρ (toUnit _ ≫ D'.c y') = toUnit _ ≫ D.c y := Over.OverMorphism.ext (by
    change (D'.P.A.hom ≫ (D'.c y').left) ≫ φ = (D'.P.A.hom ≫ f) ≫ (D.c y).left
    exact (Category.assoc _ _ _).trans ((congrArg (D'.P.A.hom ≫ ·) hc).trans (Category.assoc _ _ _).symm))
  have e₂ : (ρ (𝟙 _)).left = φ := Category.id_comp φ
  rw [← congrArg (· ≫ D.Oφ (𝟙 _) y k) e₂]
  refine Eq.trans ?_ (comp_Oφ_id D (ρ (𝟙 _)) y k).symm
  fin_cases k
  · exact congrArg (·.left) ((map_mul ρ (𝟙 _) (toUnit _ ≫ D'.c y')).trans (congrArg (ρ (𝟙 _) * ·) e₁))
  · exact congrArg (·.left) e₁
  · rfl
  · exact congrArg (·.left) (map_one ρ)
end GlobalTheory.ArcSplit
