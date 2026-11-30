-- Prove2me | solution 1 for PositivityTheory.Xgn.GeometricOfPeriods.sameComp_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:12.978383+00:00
-- url     : https://prove2.me/submissions/8cdad482-dfde-4a5d-a414-3a887459e4f8

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LocallyQuasiFiniteSpMap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GeometricOfPeriods
namespace PositivityTheory.Xgn.GeometricOfPeriods
theorem _root_.solution {K F : Type} [Field K] [Field F] (e₀ : K →+* F) (σ : F →+* ℂ) {X : Scheme.{0}}
    (s : X ⟶ Sp K) (p q : Sp ℂ ⟶ pullback s (spMap e₀)) (hp : p ≫ pullback.snd _ _ = spMap σ)
    (hq : q ≫ pullback.snd _ _ = spMap σ)
    (h : GlobalTheory.KeyFam.SameComp s (σ.comp e₀) (p ≫ pullback.fst _ _) (q ≫ pullback.fst _ _)) :
    GlobalTheory.KeyFam.SameComp (pullback.snd s (spMap e₀)) σ p q := by
  obtain ⟨hp', hq', h⟩ := h
  have e : spMap σ ≫ spMap e₀ = spMap (σ.comp e₀) := by rw [← Spec.map_comp]; rfl
  let j₀ : pullback s (spMap (σ.comp e₀)) ⟶ pullback s (spMap e₀) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap σ) (by rw [Category.assoc, e, pullback.condition])
  let j : pullback s (spMap (σ.comp e₀)) ⟶ pullback (pullback.snd s (spMap e₀)) (spMap σ) :=
    pullback.lift j₀ (pullback.snd _ _) (pullback.lift_snd _ _ _)
  have key : ∀ (p : Sp ℂ ⟶ pullback s (spMap e₀)) (hp : p ≫ pullback.snd _ _ = 𝟙 _ ≫ spMap σ) hp',
      pullback.lift p (𝟙 _) hp = pullback.lift (p ≫ pullback.fst _ _) (𝟙 _) hp' ≫ j := by
    intro p hp hp'
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [j, j₀, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [j, j₀, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
          pullback.lift_snd_assoc, hp]
    · simp only [j, Category.assoc, pullback.lift_snd]
  refine ⟨by rw [hp, Category.id_comp], by rw [hq, Category.id_comp], fun z => ?_⟩
  rw [key p _ hp', key q _ hq', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact j.continuous.image_connectedComponent_subset _ ⟨_, h z, rfl⟩
end PositivityTheory.Xgn.GeometricOfPeriods
