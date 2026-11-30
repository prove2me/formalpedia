-- Prove2me | solution 1 for PositivityTheory.Xgn.geometric_of_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:04:21.621866+00:00
-- url     : https://prove2.me/submissions/ec0f6743-3aa9-4e54-bcf2-ac7143c27474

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
import Theorems.hex_8a.hex_5a.Thm_PositivityTheory_Xgn_GeometricOfPeriods_mem_range_of_idem
import Theorems.hex_35.hex_76.Thm_PositivityTheory_Xgn_GeometricOfPeriods_eq_of_specializes_of_bij
import Theorems.hex_42.hex_19.Thm_PositivityTheory_Xgn_GeometricOfPeriods_locallyQuasiFinite_spMap
import Theorems.hex_86.hex_0c.Thm_PositivityTheory_Xgn_GeometricOfPeriods_exists_chart
import Theorems.hex_7f.hex_cb.Thm_PositivityTheory_Xgn_GeometricOfPeriods_sameComp_baseChange
import Theorems.hex_65.hex_73.Thm_PositivityTheory_Xgn_GeometricOfPeriods_sameComp_periods
import Theorems.hex_eb.hex_fe.Thm_GlobalTheory_KeyFam_lift_eq_of_sameComp_of_isIdempotentElem
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n), IsTypeFn H D.p D.q ty → (∀ y : Sp ℂ ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → Set.range y ⊆ U → ∃ P, IsPeriod (FU.Di i) ty P ∧ under y = FU.u i P) → Z.IsGeom := by
  intro E _ _ _ H D l Xo c O _ β Y U Z g ty FU i hty hy x ⟨f, hf0, hf⟩
  haveI := c.fin
  haveI := Xo.smooth
  haveI hs0 : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  let s : Xo.XF c ⟶ Sp c.F := pullback.snd _ _
  haveI hs : Smooth s := inferInstanceAs (Smooth (pullback.snd _ _))
  have hK : GlobalTheory.IsNormalScheme (Spec (.of c.F)) := inferInstance
  haveI : GlobalTheory.IsNormalScheme (Xo.XF c) := (GlobalTheory.isNormalScheme_iff _).mpr
    (GlobalTheory.forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth s ((GlobalTheory.isNormalScheme_iff _).mp hK))
  haveI : IsLocallyNoetherian (Xo.XF c) := LocallyOfFiniteType.isLocallyNoetherian s
  have hsurj : Function.Surjective (Scheme.stalkClosedPointTo Z.ξ₀).hom := by
    have h := Z.gen.bij.2
    rw [Scheme.stalkClosedPointTo_comp] at h
    intro a
    obtain ⟨b, hb⟩ := h a
    exact ⟨_, hb⟩
  have hgen : ∀ w : Xo.XF c, w ⤳ genPt Z.ξ₀ → w = genPt Z.ξ₀ := by
    intro w hw
    haveI := PositivityTheory.Xgn.GeometricOfPeriods.locallyQuasiFinite_spMap β
    haveI := Y.jQ_open
    haveI : LocallyQuasiFinite Y.j := inferInstanceAs (LocallyQuasiFinite (Y.jQ ≫ pullback.fst _ _))
    have h1 : Y.j w = genPt (Z.ξ₀ ≫ Y.j) :=
      PositivityTheory.Xgn.GeometricOfPeriods.eq_of_specializes_of_bij _ Z.gen.bij (hw.map Y.j.continuous)
    have hd := (Y.j.isDiscrete_preimage_singleton (genPt (Z.ξ₀ ≫ Y.j))).to_subtype
    have h2 : (⟨w, h1⟩ : Y.j ⁻¹' {genPt (Z.ξ₀ ≫ Y.j)}) ⤳ ⟨genPt Z.ξ₀, rfl⟩ :=
      (subtype_specializes_iff _ _).2 hw
    exact congrArg Subtype.val h2.eq
  obtain ⟨R, _, j, φ, hj, hφ, hφj, ⟨a, rfl⟩, hsp⟩ :=
    PositivityTheory.Xgn.GeometricOfPeriods.exists_chart Z.ξ₀ hsurj hgen x
  haveI : IsDomain R := hφ.isDomain φ
  let ρ : c.F →+* R := (Spec.preimage (j ≫ s)).hom
  have hρ : j ≫ s = spMap ρ := (Spec.map_preimage _).symm
  letI : Algebra c.F R := ρ.toAlgebra
  have hinc : φ.comp ρ = Z.inc := by
    have e : spMap (φ.comp ρ) = spMap Z.inc := by
      rw [← Z.over_inc, ← hφj, Category.assoc]
      change _ = spMap φ ≫ j ≫ s
      rw [hρ, ← Spec.map_comp]; rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  haveI : Algebra.FiniteType c.F R := by
    have h : LocallyOfFiniteType (spMap ρ) := by rw [← hρ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h
  have ha : IsIntegral c.F a := by
    refine IsAlgebraic.isIntegral ⟨f, hf0, hφ ?_⟩
    rw [map_zero, ← hf, ← hinc, Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hover : ∀ p : R →ₐ[c.F] ℂ, (spMap p.toRingHom ≫ j) ≫ s = spMap (algebraMap c.F ℂ) := by
    intro p
    rw [Category.assoc, hρ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact p.comp_algebraMap
  have hper : ∀ p : R →ₐ[c.F] ℂ, ∃ P, IsPeriod (FU.Di i) ty P ∧ under (spMap p.toRingHom ≫ j) = FU.u i P := by
    intro p
    refine hy _ (hover p) ?_
    rintro _ ⟨z, rfl⟩
    rw [Z.closure, Scheme.Hom.comp_apply]
    exact hsp _
  obtain ⟨b, hb⟩ := PositivityTheory.Xgn.GeometricOfPeriods.mem_range_of_idem (F := c.F) (R := R) (fun p q => by
    obtain ⟨P, hP, eP⟩ := hper p
    obtain ⟨Q, hQ, eQ⟩ := hper q
    refine GlobalTheory.KeyFam.lift_eq_of_sameComp_of_isIdempotentElem c.F (Xo.XF c) s R j p q hs hj hρ ?_
    refine PositivityTheory.Xgn.GeometricOfPeriods.sameComp_baseChange _ _ Xo.s _ _ (hover p) (hover q) ?_
    have h := PositivityTheory.Xgn.GeometricOfPeriods.sameComp_periods FU i hty hP hQ
    rw [← eP, ← eQ] at h
    exact h) a ha
  exact ⟨b, by rw [← hinc, ← hb]; rfl⟩
end PositivityTheory.Xgn
