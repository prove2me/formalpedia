-- Prove2me | solution 1 for UpperTheory.finite_extension_curve_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:01.222335+00:00
-- url     : https://prove2.me/submissions/5d855694-57bc-4584-9702-cfea6e35a678

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_6a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOne
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_76.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteExtensionCurveCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_ac.hex_a3.Thm_GlobalTheory_CurveThrough_smooth_of_dedekind_charts
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_26.hex_23.Thm_GlobalTheory_LieSemineg_dim_curve
import Theorems.hex_de.hex_f8.Thm_GlobalTheory_LieSemineg_isIntegral_curve
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_58.hex_3d.Thm_GlobalTheory_NefCurveTest_smoothOfRelativeDimension_one
import Theorems.hex_25.hex_4a.Thm_GlobalTheory_NormCurve_exists_eq_div
import Theorems.hex_3a.hex_74.Thm_GlobalTheory_NormCurve_finiteType_constHom
import Theorems.hex_62.hex_31.Thm_GlobalTheory_NormCurve_isAffineOpen_of_subsingleton
import Theorems.hex_63.hex_59.Thm_GlobalTheory_NormCurve_isField_sections
import Theorems.hex_e1.hex_32.Thm_GlobalTheory_NormCurve_surjectiveOnStalks_appLE
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_69.hex_66.Thm_GlobalTheory_ProperCurve_isProjOver_of_isProper
import Theorems.hex_40.hex_6f.Thm_GlobalTheory_Published_dim_le_of_isIntegralHom
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_29.hex_bb.Thm_GlobalTheory_TuplePoint_le_preimage_of_mem
import Theorems.hex_99.hex_e9.Thm_GlobalTheory_TuplePoint_valMap_injective
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_47.hex_2f.Thm_GlobalTheory_appTop_algebraMap_along
import Theorems.hex_d0.hex_fd.Thm_GlobalTheory_geometricallyConnected_of_isAlgClosed
import Theorems.hex_16.hex_d0.Thm_GlobalTheory_integralClosure_restrictScalars_of_isIntegral
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
section
open TopologicalSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Published
private theorem isProper_of_proj {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Sp R}
    (h : IsProjOver f) : IsProper f := by
  obtain ⟨N, i, hi, rfl⟩ := h
  have := isProper_str R N
  infer_instance
private theorem isDedekind_of_normal (X : Scheme.{0}) [IsIntegral X] [GlobalTheory.IsNormalScheme X]
    [IsLocallyNoetherian X] (hd : topologicalKrullDim X ≤ 1) (U : X.Opens) (hU : IsAffineOpen U)
    (hne : Nonempty U) : IsDedekindDomain Γ(X, U) := by
  haveI := hne
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdim : ringKrullDim Γ(X, U) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have e := IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hU.isoSpec).isHomeomorph
    exact e.symm.le.trans ((topologicalKrullDim_subspace_le X U).trans hd)
  have h3 : Ring.KrullDimLE 1 Γ(X, U) := Ring.krullDimLE_iff.2 (by exact_mod_cast hdim)
  haveI : Ring.DimensionLEOne Γ(X, U) :=
    ⟨fun {p} hp hp' => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h3 p hp hp'⟩
  haveI : IsIntegrallyClosed Γ(X, U) := inferInstance
  haveI : IsIntegralClosure Γ(X, U) Γ(X, U) (FractionRing Γ(X, U)) := inferInstance
  exact {}
private theorem isGen_toNorm : ∀ {Y : Scheme.{0}} [IsIntegral Y] {K : Type} [Field K] (x : Sp K ⟶ Y), IsGen x →
    ∀ (K' : Type) [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    [QuasiCompact (spMap (algebraMap K K') ≫ x)] [QuasiSeparated (spMap (algebraMap K K') ≫ x)],
    IsGen (spMap (algebraMap K K') ≫ x).toNormalization := by
  intro Y _ K _ x hx K' _ _ _ _ _
  obtain ⟨hxd, hxp⟩ := hx
  refine ⟨inferInstance, ?_⟩
  set f := spMap (algebraMap K K') ≫ x with hf
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hxV : ⊤ ≤ x ⁻¹ᵁ V := TuplePoint.le_preimage_of_mem x hyV
  obtain ⟨hfV, hfv⟩ := GlobalTheory.ZH.CrdCalc.valR_spMap (algebraMap K K') x V hxV
  set g := f.toNormalization with hg
  have hgV : ⊤ ≤ g ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, hg, Scheme.Hom.toNormalization_fromNormalization]; exact hfV
  let φ := Scheme.stalkClosedPointTo (R := CommRingCat.of K') g
  have hφ : Function.Surjective φ.hom := by

    intro z
    haveI := hxd
    haveI := hxp
    let vx := (Points.valMap x V hxV).hom
    let v := (Points.valMap f V hfV).hom
    have hv : ∀ a, v a = algebraMap K K' (vx a) := fun a => by
      rw [← Points.valR_eq, ← Points.valR_eq]; exact hfv a
    have hvx : Function.Injective vx := TuplePoint.valMap_injective x hxV
    have hsx : Function.Surjective (Scheme.stalkClosedPointTo (R := CommRingCat.of K) x).hom :=
      (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.surjective.comp (x.stalkMap_surjective _)
    have hxm : x (IsLocalRing.closedPoint K) ∈ V := hxV trivial
    letI : Algebra Γ(Y, V) K := vx.toAlgebra
    letI : Algebra Γ(Y, V) K' := v.toAlgebra
    haveI : IsScalarTower Γ(Y, V) K K' := IsScalarTower.of_algebraMap_eq fun a => hv a
    haveI : FaithfulSMul Γ(Y, V) K := (faithfulSMul_iff_algebraMap_injective Γ(Y, V) K).2 hvx
    haveI : IsFractionRing Γ(Y, V) K := by
      refine IsFractionRing.of_field Γ(Y, V) K fun c => ?_
      obtain ⟨t, rfl⟩ := hsx c
      letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x (IsLocalRing.closedPoint K), hxm⟩ : V)
      haveI := hV.isLocalization_stalk ⟨x (IsLocalRing.closedPoint K), hxm⟩
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hV.primeIdealOf ⟨_, hxm⟩).asIdeal.primeCompl t
      have e : ∀ s, (Scheme.stalkClosedPointTo (R := CommRingCat.of K) x).hom ((Y.presheaf.germ V _ hxm).hom s) = vx s := fun s => by
        show _ = (Points.valMap x V hxV).hom s
        rw [← Points.germ_stalkClosedPointTo_eq_valMap x V hxV]; rfl
      have hab' := congrArg (Scheme.stalkClosedPointTo (R := CommRingCat.of K) x).hom hab
      rw [map_mul] at hab'
      have hb0 : (b : Γ(Y, V)) ≠ 0 := fun h0 => b.2 (h0 ▸ Ideal.zero_mem _)
      have hb : vx b ≠ 0 := (map_ne_zero_iff _ hvx).2 hb0
      refine ⟨a, b, ?_⟩
      rw [eq_div_iff (show algebraMap Γ(Y, V) K b ≠ 0 from hb)]
      change _ * vx b = vx a
      rw [← e a, ← e b]; exact hab'
    obtain ⟨c, hc0, hint⟩ := ((IsFractionRing.isAlgebraic_iff Γ(Y, V) K K').2
      (Algebra.IsAlgebraic.isAlgebraic (R := K) z)).exists_integral_multiple
    have hvc : v c ≠ 0 := by
      rw [hv]; exact (map_ne_zero_iff _ (algebraMap K K').injective).2 ((map_ne_zero_iff _ hvx).2 hc0)
    have hmem := fun a => TupleNorm.mem_range_valMap_toNormalization f hV hfV hgV a
    obtain ⟨s1, hs1⟩ := (hmem (v c * z)).2 (by rw [Algebra.smul_def] at hint; exact hint)
    obtain ⟨s2, hs2⟩ := (hmem (v c)).2 (v.isIntegralElem_map)
    let G := f.normalization.presheaf.germ (f.fromNormalization ⁻¹ᵁ V) (g (IsLocalRing.closedPoint K')) (hgV trivial)
    have eg : ∀ s, φ.hom (G.hom s) = (Points.valMap g _ hgV).hom s := fun s => by
      rw [← Points.germ_stalkClosedPointTo_eq_valMap g _ hgV]; rfl
    have hu : IsUnit (φ.hom (G.hom s2)) := by
      refine isUnit_iff_ne_zero.2 ?_
      rw [eg, hs2]; exact hvc
    obtain ⟨u, hu'⟩ := isUnit_of_map_unit φ.hom _ hu
    refine ⟨G.hom s1 * ↑u⁻¹, ?_⟩
    rw [map_mul, eg, hs1, map_units_inv, hu', eg, hs2]
    field_simp
  have := IsClosedImmersion.spec_of_surjective φ hφ
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := CommRingCat.of K') g]
  infer_instance
private theorem finite_intClosure_ext (k : Type) {B R L : Type} [Field k] [PerfectField k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [Field R] [Algebra B R] [Field L] [Algebra R L] [Algebra B L]
    [IsScalarTower B R L] [FiniteDimensional R L]
    (h : (algebraMap B R).SurjectiveOnStalks) :
    Module.Finite B (integralClosure B L) := by
  let A := B ⧸ RingHom.ker (algebraMap B R)
  haveI : (RingHom.ker (algebraMap B R)).IsPrime := RingHom.ker_isPrime _
  letI : Algebra A R := (RingHom.kerLift (algebraMap B R)).toAlgebra
  haveI : IsScalarTower B A R := .of_algebraMap_eq fun x => (RingHom.kerLift_mk _ x).symm
  haveI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (RingHom.kerLift_injective _)
  haveI : IsFractionRing A R := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, e⟩ := NormCurve.exists_eq_div h z
    exact ⟨algebraMap B _ x, algebraMap B _ y, by
      rwa [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩
  letI : Algebra A L := ((algebraMap R L).comp (algebraMap A R)).toAlgebra
  haveI : IsScalarTower A R L := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B A L := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A R L, ← IsScalarTower.algebraMap_apply B A R,
      ← IsScalarTower.algebraMap_apply B R L]
  haveI := NormFin.finite_integralClosure_of_perfectField k A R L
  haveI : Module.Finite B (integralClosure A L) := Module.Finite.trans A _
  have h' : Module.Finite B ((integralClosure A L).restrictScalars B) := this
  rwa [integralClosure_restrictScalars_of_isIntegral] at h'
private theorem isFinite_ext {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}} (s : X ⟶ Sp k)
    [LocallyOfFiniteType s] {K : Type} [Field K] (x : Sp K ⟶ X)
    (hx : IsPreimmersion x) (K' : Type) [Field K'] [Algebra K K'] [FiniteDimensional K K']
    [QuasiCompact (spMap (algebraMap K K') ≫ x)] [QuasiSeparated (spMap (algebraMap K K') ≫ x)] :
    IsFinite (spMap (algebraMap K K') ≫ x).fromNormalization := by
  let g : Sp K' ⟶ Sp K := spMap (algebraMap K K')
  haveI hg : IsFinite g := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr inferInstance)
  let f : Sp K' ⟶ X := g ≫ x
  change IsFinite f.fromNormalization
  refine ⟨fun U hU => ?_⟩
  rw [f.fromNormalization_app hU]
  letI := (f.app U).hom.toAlgebra
  have h : Module.Finite Γ(X, U) (integralClosure Γ(X, U) Γ(Sp K', f ⁻¹ᵁ U)) := by
    by_cases hne : Nonempty (f ⁻¹ᵁ U)
    · haveI : Nonempty (x ⁻¹ᵁ U) := by
        obtain ⟨z, hz⟩ := hne
        exact ⟨⟨g z, hz⟩⟩
      letI := (NormCurve.isField_sections (f ⁻¹ᵁ U)).toField
      letI := (NormCurve.isField_sections (x ⁻¹ᵁ U)).toField
      letI := (NormCurve.constHom s U).toAlgebra
      haveI : Algebra.FiniteType k Γ(X, U) := NormCurve.finiteType_constHom s hU
      letI := (x.app U).hom.toAlgebra
      letI : Algebra Γ(Sp K, x ⁻¹ᵁ U) Γ(Sp K', f ⁻¹ᵁ U) := (g.app (x ⁻¹ᵁ U)).hom.toAlgebra
      haveI : IsScalarTower Γ(X, U) Γ(Sp K, x ⁻¹ᵁ U) Γ(Sp K', f ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
      haveI : FiniteDimensional Γ(Sp K, x ⁻¹ᵁ U) Γ(Sp K', f ⁻¹ᵁ U) :=
        IsFinite.finite_app g _ (NormCurve.isAffineOpen_of_subsingleton (x ⁻¹ᵁ U))
      refine finite_intClosure_ext k (R := Γ(Sp K, x ⁻¹ᵁ U)) ?_
      have := NormCurve.surjectiveOnStalks_appLE x hU (x ⁻¹ᵁ U) le_rfl
      rwa [← Scheme.Hom.app_eq_appLE] at this
    · have : f ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun x hx => (hne ⟨⟨x, hx⟩⟩).elim
      have : Subsingleton Γ(Sp K', f ⁻¹ᵁ U) := by rw [this]; infer_instance
      infer_instance
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2)
    (RingHom.finite_algebraMap.mpr h)
end
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
namespace UpperTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)], IsCurve k C → ∀ (K : Type) [Field K] (x : Sp K ⟶ C), IsGen x →
        ∀ (K' : Type) [Field K'] [Algebra K K'], FiniteDimensional K K' →
        ∃ (C' : Scheme.{0}) (_ : Algebra k Γ(C', ⊤)) (π : C' ⟶ C) (x' : Sp K' ⟶ C'), IsCurve k C' ∧ IsGen x' ∧
          π ≫ strHom k C = strHom k C' ∧ IsFinite π ∧ Surjective π ∧ x' ≫ π = spMap (algebraMap K K') ≫ x := by
  intro k _ _ C _ hC K _ x hx K' _ _ hfd
  obtain ⟨hs, hp, hg⟩ := hC
  haveI : IsIntegral C := LieSemineg.isIntegral_curve hs hg
  have hdC : topologicalKrullDim C = 1 := LieSemineg.dim_curve hs
  haveI : IsProper (strHom k C) := isProper_of_proj hp
  haveI : Smooth (strHom k C) := hs.smooth
  let f : Sp K' ⟶ C := spMap (algebraMap K K') ≫ x
  haveI : QuasiCompact f := QuasiCompact.of_comp f (strHom k C)
  haveI : QuasiSeparated f := QuasiSeparated.of_comp f (strHom k C)
  let π := f.fromNormalization
  let x' := f.toNormalization
  haveI hπ : IsFinite π := isFinite_ext (strHom k C) x hx.2 K'
  letI := algebraΓAlong k π
  have hstr : π ≫ strHom k C = strHom k f.normalization := comp_strHom (appTop_algebraMap_along k π)
  haveI : Algebra.IsAlgebraic K K' := inferInstance
  have hx' : IsGen x' := isGen_toNorm x hx K'

  have hgen : ∀ z : Sp K', f z = genericPoint C := by
    intro z
    haveI := hx.1
    have hd : DenseRange x := x.denseRange
    have hr : Set.range x = {f z} := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        rw [Set.mem_singleton_iff, Scheme.Hom.comp_apply, Subsingleton.elim v (spMap (algebraMap K K') z)]
      · rintro rfl
        exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    refine ((genericPoint_spec C).eq ?_).symm
    rw [isGenericPoint_def, ← hr]
    exact hd.closure_range
  have hξ : genericPoint C ∈ Set.range π := by
    obtain ⟨z⟩ : Nonempty (Sp K') := inferInstance
    refine ⟨x' z, ?_⟩
    rw [← Scheme.Hom.comp_apply, f.toNormalization_fromNormalization]
    exact hgen _
  have hsurj : Function.Surjective π := fun y =>
    (genericPoint_specializes y).mem_closed π.isClosedMap.isClosed_range hξ
  have hdim : topologicalKrullDim f.normalization = 1 :=
    ((Published.dim_le_of_isIntegralHom π).antisymm
      (PosBaseChange.dim_le_of_isClosedMap π.isClosedMap hsurj)).trans hdC
  haveI : LocallyOfFiniteType (strHom k f.normalization) := hstr ▸ inferInstance
  haveI : IsProper (strHom k f.normalization) := hstr ▸ inferInstance
  haveI : IsLocallyNoetherian f.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (strHom k f.normalization)
  haveI : IsIntegral f.normalization := inferInstance
  haveI : GlobalTheory.IsNormalScheme f.normalization := inferInstance
  have hD := isDedekind_of_normal f.normalization hdim.le
  haveI : Smooth (strHom k f.normalization) :=
    CurveThrough.smooth_of_dedekind_charts k _ _ hD
  refine ⟨f.normalization, inferInstance, π, x', ⟨?_, ?_, ?_⟩, hx', hstr, hπ, ⟨hsurj⟩,
    f.toNormalization_fromNormalization⟩
  · exact NefCurveTest.smoothOfRelativeDimension_one _ hdim
  · exact ProperCurve.isProjOver_of_isProper _ hdim
  · exact geometricallyConnected_of_isAlgClosed _
end UpperTheory
