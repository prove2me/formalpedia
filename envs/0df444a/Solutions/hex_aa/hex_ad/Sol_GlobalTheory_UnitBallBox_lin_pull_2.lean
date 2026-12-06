-- Prove2me | solution 2 for GlobalTheory.UnitBallBox.lin_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:47.466202+00:00
-- url     : https://prove2.me/submissions/fc50c6c7-b7ab-41da-9054-82137bf7b035

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsLeastOfDiscrete
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FamEqOnClassOfEq
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LinOfSval
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyMultilinearMapStatement
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegreeStatement
import Definitions.hex_ff.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamThrough
import Theorems.hex_58.hex_7e.Thm_GlobalTheory_IntegralCoord_gs_appTop
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_IntegralCoord_lin_of_sval
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_IntegralCoord_specMap_appTop
import Theorems.hex_e3.hex_68.Thm_GlobalTheory_NuBox_lin_of_sval
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnitBallBox
variable {R : Type} [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
variable {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
namespace GlobalTheory.UnitBallBox
theorem _root_.solution {D : DegPre R} {α : D.X} {l : ℕ} (c : Fin l → R) (β : D.SecB k α) (f : Fin l → D.SecB k α)
    (hβ : ∀ jj, β.f jj = ∑ a, constFn D.P.A.hom _ (c a) * (f a).f jj)
    (βF : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)))
    (fF : Fin l → LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F α) (DegPre.famε k)))
    (h : GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) βF
      (D.famφB α) (DegPre.famε k) β (DegPre.prB D F).left 1)
    (hf : ∀ a, GeneratorPullback.SecScal D.P.L (DegPre.famφ D F α) (DegPre.famε k) (fF a)
      (D.famφB α) (DegPre.famε k) (f a) (DegPre.prB D F).left 1) (jj) :
    βF.f jj = ∑ a, DegPre.constBF D F (algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (c a))) _ *
      (fF a).f jj := by
  refine NuBox.lin_of_sval D.P.isLB
    (fun a => gF D F (algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (c a)))) fF (fun y J hJ => ?_) jj
  rw [← SectionScalarValuation.secScal_sval h (𝟙 _) y hJ, SectionScalarValuation.sval_lin (fun a => scal D.P.A.hom (c a)) f hβ _ y hJ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SectionScalarValuation.secScal_sval (hf a) (𝟙 _) y hJ]
  refine congrArg (· * _) ?_
  let g : R →+* F := (algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))
  have hTF : jFK (R := R) F ≫ jK R = Spec.map (CommRingCat.ofHom g) := by
    show Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have g₁ : (𝟙 _ ≫ (DegPre.prB D F).left) ≫ D.P.A.hom =
      (fst (TF (R := R) F) D.P.A).left ≫ Spec.map (CommRingCat.ofHom g) := by
    rw [Category.id_comp, Over.w, ← hTF]
    exact (Over.w (fst (TF (R := R) F) D.P.A)).symm
  refine (IntegralCoord.gs_appTop _ D.P.A.hom y _).trans ?_
  rw [g₁, ← IntegralCoord.gs_appTop, IntegralCoord.specMap_appTop, Iso.inv_hom_id_apply]
  exact ((IntegralCoord.gs_appTop (𝟙 _) (fst (TF (R := R) F) D.P.A).left y _).trans (by rw [Category.id_comp]; rfl)).symm
end GlobalTheory.UnitBallBox
