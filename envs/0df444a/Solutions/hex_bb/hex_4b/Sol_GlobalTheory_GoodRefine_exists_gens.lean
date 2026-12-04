-- Prove2me | solution 1 for GlobalTheory.GoodRefine.exists_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:00:57.376571+00:00
-- url     : https://prove2.me/submissions/0fe09db0-a397-4252-ae46-d694d72af29b

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AdjoinRatiosOfSpanEqTop
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRefinedFlagChartIntegralPointsInOpen
import Theorems.hex_6f.hex_57.Thm_GlobalTheory_GoodRefine_sp_comp
import Theorems.hex_49.hex_a2.Thm_GlobalTheory_GoodRefine_sp_inj
import Theorems.hex_50.hex_20.Thm_GlobalTheory_GoodRefine_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.GoodRefine
namespace GlobalTheory.GoodRefine
theorem _root_.solution {O : Type} [CommRing O] {X : Scheme.{0}} (s : X ⟶ Sp O) [LocallyOfFiniteType s]
    {S : Set X} (hS : IsOpen S) {R V F : Type} [CommRing R] [CommRing V] [IsLocalRing V] [Field F]
    (w : Sp R ⟶ X) (b : O →+* R) (hb : w ≫ s = spMap b) (a : V →+* F) (ψ : R →+* F) (y' : Sp V ⟶ X)
    (hy : spMap ψ ≫ w = spMap a ≫ y') (hr : Set.range y' ⊆ S) :
    ∃ g : R, ψ g ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (i : R →+* R'), IsUnit (i g) → ∃ cs : Finset R',
      (∀ ψ' : R' →+* F, ψ'.comp i = ψ → ∀ x ∈ cs, ψ' x ∈ a.range) ∧
      ∀ (V₁ F₁ : Type) [CommRing V₁] [CommRing F₁] (a₁ : V₁ →+* F₁), Function.Injective a₁ →
        ∀ ψ₁ : R' →+* F₁, (∀ o, ψ₁ (i (b o)) ∈ a₁.range) → (∀ x ∈ cs, ψ₁ x ∈ a₁.range) →
        ∃ y₁ : Sp V₁ ⟶ X, spMap (ψ₁.comp i) ≫ w = spMap a₁ ≫ y₁ ∧ Set.range y₁ ⊆ S := by
  classical
  obtain ⟨C, ι, hι, hmem, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X) (x := y' (IsLocalRing.closedPoint V)) (U := ⟨S, hS⟩) (hr ⟨_, rfl⟩)
  change Sp C ⟶ X at ι
  have hry : Set.range y' ⊆ Set.range ι := by
    have htop : y' ⁻¹ᵁ ι.opensRange = ⊤ := (IsLocalRing.closedPoint_mem_iff (y' ⁻¹ᵁ ι.opensRange)).1 hmem
    rintro _ ⟨p, rfl⟩
    have : p ∈ y' ⁻¹ᵁ ι.opensRange := by rw [htop]; trivial
    exact this
  obtain ⟨γ, hγ⟩ := exists_lift ι y' hry
  obtain ⟨β, hβ⟩ : ∃ β : O →+* C, spMap β = ι ≫ s := ⟨(Spec.preimage (ι ≫ s)).hom, Spec.map_preimage _⟩
  have hft : β.FiniteType := by
    have : LocallyOfFiniteType (spMap β) := by rw [hβ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  letI := β.toAlgebra
  obtain ⟨t, ht⟩ := (show Algebra.FiniteType O C from hft).out
  let p₀ : Sp F := (⊥ : PrimeSpectrum F)
  have hp : spMap ψ p₀ ∈ w ⁻¹ᵁ ι.opensRange := by
    apply hry
    refine ⟨spMap a p₀, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hy, Scheme.Hom.comp_apply]
  obtain ⟨_, ⟨g, rfl⟩, hg1, hg2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (spMap ψ p₀ : PrimeSpectrum R) ∈ ((w ⁻¹ᵁ ι.opensRange : (Sp R).Opens) : Set (Sp R)) from hp)
    (w ⁻¹ᵁ ι.opensRange).isOpen
  refine ⟨g, fun h0 => hg1 (show ψ g ∈ (⊥ : Ideal F) from h0), fun R' _ i hu => ?_⟩
  have hri : Set.range (spMap i ≫ w) ⊆ Set.range ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply]
    apply hg2
    intro hm
    exact (show PrimeSpectrum R' from p).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu)
  obtain ⟨φ, hφ⟩ := exists_lift ι _ hri
  have hφβ : φ.comp β = i.comp b := by
    apply sp_inj
    rw [← sp_comp, ← sp_comp, hβ, ← hb, ← Category.assoc, hφ, Category.assoc]
  refine ⟨t.image φ, fun ψ' hψ x hx => ?_, fun V₁ F₁ _ _ a₁ ha ψ₁ h1 h2 => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
    have : ψ'.comp φ = a.comp γ := by
      apply sp_inj
      rw [← cancel_mono ι, ← sp_comp, ← sp_comp, Category.assoc, Category.assoc, hφ, hγ, ← hy, ← hψ, ← sp_comp,
        Category.assoc]
    exact ⟨γ u, (DFunLike.congr_fun this u).symm⟩
  · have hall : ∀ u : C, (ψ₁.comp φ) u ∈ a₁.range := by
      intro u
      have hu : u ∈ Algebra.adjoin O (t : Set C) := by rw [ht]; trivial
      induction hu using Algebra.adjoin_induction with
      | mem x hx => exact h2 _ (Finset.mem_image_of_mem _ hx)
      | algebraMap r =>
        have := DFunLike.congr_fun hφβ r
        change ψ₁ ((φ.comp β) r) ∈ _
        rw [this]; exact h1 r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    let eq := RingEquiv.ofBijective a₁.rangeRestrict ⟨fun x y h => ha (congrArg Subtype.val h), a₁.rangeRestrict_surjective⟩
    let γ₁ : C →+* V₁ := eq.symm.toRingHom.comp ((ψ₁.comp φ).codRestrict a₁.range hall)
    have hγ₁ : a₁.comp γ₁ = ψ₁.comp φ := by
      ext u
      exact congrArg Subtype.val (eq.apply_symm_apply ((ψ₁.comp φ).codRestrict a₁.range hall u))
    refine ⟨spMap γ₁ ≫ ι, ?_, ?_⟩
    · rw [← Category.assoc, sp_comp, hγ₁, ← sp_comp, ← sp_comp, Category.assoc, Category.assoc, hφ]
    · rintro _ ⟨p, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact hsub ⟨_, rfl⟩
end GlobalTheory.GoodRefine
