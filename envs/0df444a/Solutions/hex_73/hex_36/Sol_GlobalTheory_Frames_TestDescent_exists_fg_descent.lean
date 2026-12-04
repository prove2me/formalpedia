-- Prove2me | solution 1 for GlobalTheory.Frames.TestDescent.exists_fg_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:52.267605+00:00
-- url     : https://prove2.me/submissions/584d70e8-7768-4054-84dc-ed97fea0304d

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFactorOpenImmersion
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliPointFromFgSubalgebra
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFgSubalgebraDescAway
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMapStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatricesStatement
import Definitions.hex_4b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePointStatement
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChangeStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRingStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFrameTestRingStatement
import Definitions.hex_66.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPointsStatement
import Definitions.hex_c3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameEqOfBaseChangeInjectiveStatement
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointsGluePrincipalCoverStatement
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Theorems.hex_e6.hex_77.Thm_GlobalTheory_Frames_TestDescent_spec_comp_alg
import Theorems.hex_b3.hex_ea.Thm_GlobalTheory_Frames_TestDescent_exists_chart_cover
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_Frames_TestDescent_exists_descent_of_local
import Theorems.hex_95.hex_75.Thm_GlobalTheory_Frames_TestDescent_x_of_descended
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_97.hex_59.Thm_GlobalTheory_T_exists_framedPoint_baseChange_algebraMap
import Theorems.hex_39.hex_26.Thm_GlobalTheory_T_exists_universalFrame_testRing
import Theorems.hex_ce.hex_77.Thm_GlobalTheory_T_universalFrame_classifies_framedPoints
import Theorems.hex_a6.hex_ea.Thm_GlobalTheory_exists_fg_subalgebra_desc_away
import Theorems.hex_ae.hex_d7.Thm_GlobalTheory_moduli_point_from_fg_subalgebra
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.TestDescent
open GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
set_option maxHeartbeats 800000
namespace GlobalTheory.Frames.TestDescent
theorem _root_.solution (hB : Out.SecBaseChangeSt) {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) :
    ∃ S₁ : Subalgebra c.F S, S₁.FG ∧ ∃ y₁ : FrPt Xo c S₁, FrMap S₁.val y₁ y := by
  obtain ⟨S₀, hS₀, x₀, hx₀, hx⟩ := GlobalTheory.moduli_point_from_fg_subalgebra E H Dw l Xo c S y.x y.x_over
  obtain ⟨xF, n, g, p, j, y₀, hxF, hg, hj, hfac⟩ := exists_chart_cover hB x₀ hx₀
  let h : Fin n → S := fun i => (g i : S)
  have hs : Ideal.span (Set.range h) = ⊤ := by
    have := congrArg (Ideal.map S₀.val) hg
    rwa [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at this
  choose A π X s u hu using fun i => GlobalTheory.T.exists_universalFrame_testRing hB E H Dw l Xo c (p i) (y₀ i)
  choose z hz using fun i => GlobalTheory.T.exists_framedPoint_baseChange_algebraMap hB E H Dw l Xo c _ _
    (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))) y
  choose ψ hψ using fun i => hfac i (Localization.Away (h i))
    ((IsScalarTower.toAlgHom c.F S (Localization.Away (h i))).comp S₀.val)
    (IsLocalization.Away.algebraMap_isUnit (h i))
  have hzx : ∀ i, (z i).x = spMap (ψ i).toRingHom ≫ (y₀ i).x := by
    intro i
    rw [← (hj i).2.1, ← Category.assoc, ← hψ, Category.assoc, hxF, spec_comp_alg, Category.assoc, hx, (hz i).1]
  choose a ha hau using fun i =>
    (GlobalTheory.T.universalFrame_classifies_framedPoints hB E H Dw l Xo c _ _ (y₀ i) (π i) (X i) (s i) (u i) (hu i) _ (z i) (ψ i) (hzx i)).exists
  obtain ⟨S₁, h₁, hS₁, hle, hh, hs₁, hd⟩ := GlobalTheory.exists_fg_subalgebra_desc_away c.F S S₀ hS₀ n h
    (fun i => (A i).R) (fun i => inferInstance) a hs
  choose κ a' hκ hinj hκa using hd
  choose v hv using fun i => GlobalTheory.T.exists_framedPoint_baseChange_algebraMap hB E H Dw l Xo c _ _ (a' i) (u i)
  let incl : S₀ →ₐ[c.F] S₁ := Subalgebra.inclusion hle
  refine ⟨S₁, hS₁, exists_descent_of_local hB y S₁ (spMap incl.toRingHom ≫ x₀) ?_ ?_ h h₁ hh hs hs₁ κ hκ z hz v
    (fun i => ?_) (fun i => cancel _ _ (hv i) ((hκa i).symm ▸ hau i))⟩
  · rw [Category.assoc, hx₀, sOf, sOf, ← spec_comp]
    rfl
  · rw [← Category.assoc, ← spec_comp_alg, ← hx]
    rfl
  · have hg₁ : incl (g i) = h₁ i := Subtype.ext (hh i).symm
    obtain ⟨ψ', hψ'⟩ := hfac i (Localization.Away (h₁ i))
      ((IsScalarTower.toAlgHom c.F S₁ (Localization.Away (h₁ i))).comp incl) (by
        rw [AlgHom.comp_apply, hg₁]
        exact IsLocalization.Away.algebraMap_isUnit (h₁ i))
    have e1 : (κ i).comp ((IsScalarTower.toAlgHom c.F S₁ (Localization.Away (h₁ i))).comp incl) =
        (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))).comp S₀.val :=
      AlgHom.ext fun t => hκ i (incl t)
    obtain ⟨u₀, hu₀, hch⟩ := (hu i).2
    have t := x_of_descended xF (j i) (y₀ i) (hj i) (κ i) (hinj i) _ _ e1 ψ' (ψ i) hψ' (hψ i) (π i) (a' i)
      (by rw [hκa, ha]) (u i) (hch.1.trans hu₀.1) (v i) (hv i)
    rw [t, hxF, spec_comp_alg, Category.assoc]
    rfl
end GlobalTheory.Frames.TestDescent
