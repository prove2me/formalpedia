-- Prove2me | solution 1 for GlobalTheory.VerticalUnit.exists_const_mul_eq_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:37.234649+00:00
-- url     : https://prove2.me/submissions/b2430d79-bbc1-44dc-8603-d37044a0277a

import Mathlib
import Definitions.hex_8b.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransSec
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Theorems.hex_d3.hex_f0.Thm_GlobalTheory_VerticalUnit_UnitAt_mul
import Theorems.hex_bc.hex_85.Thm_GlobalTheory_VerticalUnit_UnitAt_ne_zero
import Theorems.hex_25.hex_19.Thm_GlobalTheory_VerticalUnit_isOpen_unitAt
import Theorems.hex_94.hex_97.Thm_GlobalTheory_VerticalUnit_exists_unit_eq
import Theorems.hex_b3.hex_01.Thm_GlobalTheory_VerticalUnit_exists_basicOpen
import Theorems.hex_22.hex_5f.Thm_GlobalTheory_VerticalUnit_app_constFn
import Theorems.hex_da.hex_4f.Thm_GlobalTheory_VerticalUnit_exists_fibre_generic
import Theorems.hex_1c.hex_14.Thm_GlobalTheory_VerticalUnit_ffMap_germ
import Theorems.hex_7f.hex_28.Thm_GlobalTheory_VerticalUnit_ffMap_bijective
import Theorems.hex_9d.hex_95.Thm_GlobalTheory_VerticalUnit_unitAt_of_isUnit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_DvrModel_coe_pull_g
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_43.hex_91.Thm_GlobalTheory_genericPoint_mem_opens
import Theorems.hex_68.hex_df.Thm_GlobalTheory_germToFunctionField_res
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_79.hex_b7.Thm_GlobalTheory_isIso_stalkMap_of_flat_of_surjectiveOnStalks
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_37.hex_62.Thm_GlobalTheory_nonempty_inf_of_isIntegral
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.VerticalUnit
open MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.MBX
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.VerticalUnit
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] (X : Over (Sp R)) (Y : Scheme.{0}) (φ : Y ⟶ X.left) (p : Y ⟶ Sp K) (M : LB X.left) (c : LB.Gen (M.pull φ)), Smooth X.hom → QuasiCompact X.hom → GeometricallyConnected X.hom → IsPullback φ p X.hom (spMap (algebraMap R K)) → M.IsLB → c.IsGen → ∀ v : Sp R, ∃ (f : R) (a : Kˣ), f ∉ v.asIdeal ∧ ∀ i : M.ι, ∃ u : Γ(X.left, M.U i ⊓ X.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f)ˣ, ∀ (W : Y.Opens) (h₁ : W ≤ (M.pull φ).U fun _ => i) (h₂ : W ≤ φ ⁻¹ᵁ (M.U i ⊓ X.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f)), (φ.appLE _ W h₂).hom (u : Γ(X.left, _)) = ReciprocityTheory.ChartRestriction.G.Geo.Tor.constFn p W (a : K) * resG Y h₁ (c.s fun _ => i : Γ(Y, _)) := by
  intro R K _ _ _ _ _ _ X Y φ p M c hsm hqc hgc H hM hc v
  have := forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ X.hom hsm hgc
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.hom
  have : IsIntegral Y := DvrModel.isIntegral_of_geometricallyIntegral H
  have := isNormalScheme_of_smooth X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  have hinj := IsFractionRing.injective R K
  have : Flat φ := MorphismProperty.of_isPullback (P := @Flat) H.flip
    (Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance))
  have : IsPreimmersion φ := MorphismProperty.of_isPullback (P := @IsPreimmersion) H.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors R))
  have := isIso_stalkMap_of_flat_of_surjectiveOnStalks φ
  have lift : ∀ x : X.left, (X.hom x).asIdeal = ⊥ → ∃ y, φ y = x := fun x hx => by
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H x (⊥ : PrimeSpectrum K)
      (PrimeSpectrum.ext (hx.trans (Ideal.comap_bot_of_injective _ hinj).symm))
    exact ⟨y, hy⟩
  have hφ : φ (genericPoint Y) ⤳ genericPoint X.left := by
    obtain ⟨y, hy⟩ := (Flat.generalizingMap φ).stableUnderGeneralization_range
      (genericPoint_specializes (φ (genericPoint Y))) ⟨_, rfl⟩
    exact hy ▸ (genericPoint_specializes y).map φ.continuous
  have hne : ∀ (V : X.left.Opens) [Nonempty V], Nonempty (φ ⁻¹ᵁ V) := fun V _ =>
    ⟨⟨_, hφ.mem_open V.isOpen (genericPoint_mem_opens V)⟩⟩
  have hne' : ∀ i [Nonempty (M.U i)], Nonempty ((M.pull φ).U fun _ => i) := fun i _ => by
    rw [DvrModel.pull_U]; exact hne _
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨genericPoint X.left, trivial⟩⟩
  have hb := ffMap_bijective φ hφ
  obtain ⟨r, hr⟩ : ∃ r : M.ι → X.left.functionField, ∀ i [Nonempty ((M.pull φ).U fun _ => i)],
      ffMap φ hφ (r i) = Y.germToFunctionField _ (c.s fun _ => i).val := by
    have : ∀ i, ∃ t : X.left.functionField, ∀ [Nonempty ((M.pull φ).U fun _ => i)],
        ffMap φ hφ t = Y.germToFunctionField _ (c.s fun _ => i).val := fun i => by
      by_cases h : Nonempty ((M.pull φ).U fun _ => i)
      · exact (hb.2 (Y.germToFunctionField _ (c.s fun _ => i).val)).imp fun _ h => h
      · exact ⟨0, @fun h' => (h h').elim⟩
    exact ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩
  let k : K →+* Γ(Y, ⊤) := (p.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let κ : K →+* X.left.functionField := (RingEquiv.ofBijective (ffMap φ hφ).hom hb).symm.toRingHom.comp
    ((Y.germToFunctionField ⊤).hom.comp k)
  have hκ : ∀ a, ffMap φ hφ (κ a) = Y.germToFunctionField ⊤ (ReciprocityTheory.ChartRestriction.G.Geo.Tor.constFn p ⊤ a) := fun a =>
    (RingEquiv.ofBijective (ffMap φ hφ).hom hb).apply_symm_apply _
  have hr0 : ∀ i x, x ∈ M.U i → r i ≠ 0 := fun i x hx h => by
    have : Nonempty (M.U i) := ⟨⟨x, hx⟩⟩
    have := hne' i
    have e := hr i
    rw [h, map_zero] at e
    exact ((Units.isUnit _).map _).ne_zero e.symm
  have htr : ∀ i j x t, x ∈ M.U i → x ∈ M.U j → UnitAt x (t * r j) → UnitAt x (t * r i) := by
    intro i j x t hi hj h
    have : Nonempty (M.U i) := ⟨⟨x, hi⟩⟩
    have : Nonempty (M.U j) := ⟨⟨x, hj⟩⟩
    have : Nonempty (M.U i ⊓ M.U j : X.left.Opens) := ⟨⟨x, hi, hj⟩⟩
    have := hne' i
    have := hne' j
    have := nonempty_inf_of_isIntegral ((M.pull φ).U fun _ => i) ((M.pull φ).U fun _ => j)
    have e : r i = X.left.germToFunctionField _ (M.g i j).val * r j := hb.1 (by
      have e := congrArg (Y.germToFunctionField _) (congrArg Units.val (hc (fun _ => i) fun _ => j))
      rw [Units.val_mul, map_mul, DvrModel.coe_pull_g, ← ffMap_germ φ hφ] at e
      rw [map_mul, hr, hr]
      exact (germToFunctionField_res _ _).symm.trans (e.trans (congrArg _ (germToFunctionField_res _ _))))
    rw [e, mul_left_comm]
    exact UnitAt.mul ⟨Units.map (X.left.presheaf.germ (M.U i ⊓ M.U j) x ⟨hi, hj⟩).hom (M.g i j),
      X.left.presheaf.germ_stalkSpecializes_apply _ _ _⟩ h
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, v.asIdeal ≠ ⊥ → ∃ ξ, (∃ i, ξ ∈ M.U i ∧ UnitAt ξ (κ a * r i)) ∧
      Order.coheight ξ = 1 ∧ ∀ x, X.hom x = v → ξ ⤳ x := by
    by_cases hv : v.asIdeal = ⊥
    · exact ⟨1, fun h => (h hv).elim⟩
    obtain ⟨ξ, π, hπ, hξ, hd, hirr⟩ := exists_fibre_generic X.hom v hv
    obtain ⟨i, hi⟩ := LB.mem_of_cover hM ξ
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hirr (hr0 i ξ hi)
    have hπ' : algebraMap R K π ≠ 0 := (map_ne_zero_iff _ hinj).2 hπ
    have e : algebraMap _ X.left.functionField (X.left.presheaf.germ ⊤ ξ trivial (ReciprocityTheory.ChartRestriction.G.Geo.Tor.constFn X.hom ⊤ π)) =
        κ (algebraMap R K π) := hb.1 (by
      rw [hκ, ← app_constFn H.w, ← φ.appLE_eq_app]
      exact (congrArg (ffMap φ hφ) (X.left.presheaf.germ_stalkSpecializes_apply _ _ _)).trans
        (ffMap_germ φ hφ ⊤ ⊤ le_top _))
    refine ⟨Units.mk0 _ hπ' ^ (-n), fun _ => ⟨ξ, ⟨i, hi, u, ?_⟩, ?_, hξ⟩⟩
    · rw [hu, e, Units.smul_def, Algebra.smul_def, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0,
        mul_left_comm, ← zpow_add₀ ((map_ne_zero κ).2 hπ'), neg_add_cancel, zpow_zero, _root_.mul_one]
    · have e := IsDiscreteValuationRing.ringKrullDim_eq_one (X.left.presheaf.stalk ξ)
      rw [ringKrullDim_stalk_eq_coheight] at e
      exact_mod_cast e
  obtain ⟨f, hf, hf'⟩ := exists_basicOpen X.hom v {x | ∃ i, x ∈ M.U i ∧ UnitAt x (κ a * r i)} (by
    rw [Set.setOf_exists]
    exact isOpen_iUnion fun i => (M.U i).isOpen.inter (isOpen_unitAt _)) (fun x hx => by
    obtain ⟨y, rfl⟩ := lift x hx
    obtain ⟨i, hi⟩ := LB.mem_of_cover hM (φ y)
    have : Nonempty (M.U i) := ⟨⟨_, hi⟩⟩
    have := hne' i
    exact ⟨i, hi, (unitAt_of_isUnit φ hφ (a.isUnit.map k) trivial (hκ a)).mul
      (unitAt_of_isUnit φ hφ (Units.isUnit _) ((DvrModel.pull_U M φ _).ge hi) (hr i))⟩) ha
  refine ⟨f, a, hf, fun i => ?_⟩
  by_cases hV : Nonempty (M.U i ⊓ X.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f : X.left.Opens)
  swap
  · refine ⟨1, fun W h₁ h₂ => ?_⟩
    obtain rfl : W = ⊥ := eq_bot_iff.2 fun y hy => (hV ⟨⟨_, h₂ hy⟩⟩).elim
    exact Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := exists_unit_eq (M.U i ⊓ X.hom ⁻¹ᵁ PrimeSpectrum.basicOpen f) (κ a * r i)
    (mul_ne_zero ((map_ne_zero κ).2 a.ne_zero) (hr0 i _ hV.some.2.1)) fun x hx h1 => by
      obtain ⟨j, hj, h⟩ := hf' x hx.2 h1
      exact htr i j x _ hx.1 hj h
  refine ⟨u, fun W h₁ h₂ => ?_⟩
  by_cases hW : Nonempty W
  swap
  · obtain rfl : W = ⊥ := eq_bot_iff.2 fun y hy => (hW ⟨⟨_, hy⟩⟩).elim
    exact Subsingleton.elim _ _
  have : Nonempty ((M.pull φ).U fun _ => i) := ⟨⟨_, h₁ hW.some.2⟩⟩
  refine Y.germToFunctionField_injective W ((ffMap_germ φ hφ _ W h₂ _).symm.trans ?_)
  rw [hu, map_mul, map_mul, hκ, hr]
  refine congrArg₂ (· * ·) ?_ (germToFunctionField_res h₁ _).symm
  exact (germToFunctionField_res (le_top : W ≤ ⊤) _).symm.trans (congrArg _ (res_appLE_apply p _ _ _))
end GlobalTheory.VerticalUnit
