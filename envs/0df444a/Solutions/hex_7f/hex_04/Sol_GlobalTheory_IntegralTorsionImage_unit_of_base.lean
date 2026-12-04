-- Prove2me | solution 1 for GlobalTheory.IntegralTorsionImage.unit_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:54.396328+00:00
-- url     : https://prove2.me/submissions/4ee12448-cf23-4309-b6c1-9fe42886dce9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_0c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIndepCoords
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_e4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsionStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_BoxExpansion_constVal_eq
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_ExpansionSingleValued_gs_scal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans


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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.IntegralTorsionImage
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding pw pw_trans
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.BoxExpansion
variable {F : Type} [CommRing F] {X Y Y' : Scheme.{0}} {L : LB X} {K K₃ : Type} [Fintype K] [Fintype K₃]
namespace GlobalTheory.IntegralTorsionImage
theorem _root_.solution {π : Y ⟶ Spec (CommRingCat.of F)} (hπ : Function.Surjective π.appTop.hom)
    (e : Spec (CommRingCat.of F) ⟶ Y) (he : e ≫ π = 𝟙 _) (u : Γ(Y, ⊤)ˣ) :
    ∃ (a : F) (b : Γ(Spec (CommRingCat.of F), ⊤)ˣ), (∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z),
      (gm r z ⊤ u).val = constHomVal (r ≫ π) z a) ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of F)) (z : Z),
      (gm r z ⊤ b).val = constHomVal r z a := by
  obtain ⟨b, hb⟩ := hπ u.val
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv).2 b
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), (gm r z ⊤ u).val = constHomVal (r ≫ π) z a := fun Z r z =>
    (gs_unit r z ⊤ trivial u).symm.trans ((congrArg (gs r z ⊤) hb.symm).trans
      ((gs_scal π r z a).trans (constVal_eq _ _ _)))
  refine ⟨a, pullU e ⊤ u, v, fun Z r z => ?_⟩
  refine (congrArg Units.val (gm_pull r e z ⊤ trivial u)).trans ((v _ _ z).trans ?_)
  rw [Category.assoc, he, Category.comp_id]
end GlobalTheory.IntegralTorsionImage
