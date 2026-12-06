-- Prove2me | solution 2 for P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:21.458699+00:00
-- url     : https://prove2.me/submissions/3ced5860-6b0d-4984-9689-38d05d02ad20

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀]
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution {D : DegPre R₀} {D' : DegPre R} {f : Sp R ⟶ Sp R₀} {Φ : D'.P.A.left ⟶ D.P.A.left}
    (gp : IsGrpPullback D'.P.A D.P.A f Φ) {x : D'.X} {x₀ : D.X} (hc : (D'.c x).left ≫ Φ = f ≫ (D.c x₀).left)
    (κ : Fin 4) : D'.famφB x κ ≫ Φ = Φ ≫ D.famφB x₀ κ := by
  let P := pushHom gp D'.P.A
  have h1 : (P (𝟙 _)).left = Φ := Category.id_comp _
  have h2 : P (cP D' _ x) = cP D _ x₀ := Over.OverMorphism.ext (by
    show (D'.P.A.hom ≫ (D'.c x).left) ≫ Φ = (D'.P.A.hom ≫ f) ≫ (D.c x₀).left
    rw [Category.assoc, Category.assoc]
    exact congrArg _ hc)
  have key : ∀ (a : D'.P.A ⟶ D'.P.A) (b : D.P.A ⟶ D.P.A), P a = P (𝟙 _) ≫ b → a.left ≫ Φ = Φ ≫ b.left :=
    fun a b e => (congrArg (fun q => q.left) e).trans (congrArg (· ≫ b.left) h1)
  fin_cases κ
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine key (𝟙 _ * cP D' _ x) (𝟙 _ * cP D _ x₀) ?_
    rw [map_mul, MonObj.comp_mul, Category.comp_id, comp_cP, h2]
  · refine key (cP D' _ x) (cP D _ x₀) ?_
    rw [comp_cP, h2]
  · refine key 1 1 ?_
    rw [map_one, MonObj.comp_one]
end GlobalTheory.ArcQ.FrAgree
