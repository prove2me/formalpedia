-- Prove2me | solution 1 for GlobalTheory.GenericTriv.exists_unit_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:06:04.058017+00:00
-- url     : https://prove2.me/submissions/db7eca54-aa9a-4da8-b785-5c35794e221c

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Theorems.hex_b6.hex_1d.Thm_GlobalTheory_GenericTriv_cst_spMap
import Theorems.hex_b4.hex_06.Thm_GlobalTheory_GenericTriv_isUnit_cst
import Theorems.hex_98.hex_1c.Thm_GlobalTheory_GenericTriv_cst_one
import Theorems.hex_f3.hex_48.Thm_GlobalTheory_DvrModel_existsUnique_isUnit_appLE_eq
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_81.hex_3e.Thm_GlobalTheory_SecSpread_cst_mul
import Theorems.hex_67.hex_b1.Thm_GlobalTheory_SecSpread_ext_generic
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_SecSpread_isUnit_cst
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericTriv
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.GenericTriv
theorem _root_.solution {R V : Type} [CommRing R] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (g : R →+* V) (hg : Function.Injective g) (f : X ⟶ Sp R) (π : Y ⟶ X) (p : Y ⟶ Sp V) [Smooth p]
    [GeometricallyIntegral p] (hw : π ≫ f = p ≫ spMap g) (e : Sp R ⟶ X) (e' : Sp V ⟶ Y) (he : e' ≫ p = 𝟙 _)
    (he' : e' ≫ π = spMap g ≫ e) {N : LB X} (hN : N.IsLB) (σ : N.Sec) {a : R} (ha : a ≠ 0) (ρ : (N.pull e).Gen)
    (hρ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (i : N.ι), e (r z) ∈ N.U i →
      gs (r ≫ e) z (N.U i) (σ.f i) = cst r z a * (gm r z ((N.pull e).U fun _ => i) (ρ.s fun _ => i)).val)
    (hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (i : N.ι), (f (r z)).asIdeal = ⊥ → r z ∈ N.U i →
      IsUnit (gs r z (N.U i) (σ.f i)))
    (y : Y) (i : N.ι) (hy : π y ∈ N.U i) : ∃ u, IsUnit u ∧ gs π y (N.U i) (σ.f i) = cst (π ≫ f) y a * u := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra V K), IsFractionRing V K :=
    ⟨FractionRing V, inferInstance, inferInstance, inferInstance⟩
  let ξ : Sp K ⟶ Sp V := spMap (algebraMap V K)
  obtain ⟨Y', j, q, hK⟩ : ∃ (Y' : Scheme.{0}) (j : Y' ⟶ Y) (q : Y' ⟶ Sp K), IsPullback j q p ξ :=
    ⟨_, _, _, IsPullback.of_hasPullback p ξ⟩
  have hs := IsPullback.of_hasPullback p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)))
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral_of_geometricallyIntegral hs
  obtain ⟨eK, h₁, h₂⟩ : ∃ eK : Sp K ⟶ Y', eK ≫ j = ξ ≫ e' ∧ eK ≫ q = 𝟙 _ :=
    ⟨hK.lift (ξ ≫ e') (𝟙 _) (by rw [Category.assoc, he]; simp), hK.lift_fst _ _ _, hK.lift_snd _ _ _⟩
  have ha' : algebraMap V K (g a) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective V K), map_ne_zero_iff _ hg]; exact ha
  have hinv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp K) (z : Z),
      cst r z (algebraMap V K (g a)) * cst r z (algebraMap V K (g a))⁻¹ = 1 := fun Z r z => by
    rw [← SecSpread.cst_mul, mul_inv_cancel₀ ha', cst_one]
  let U : N.ι → Y.Opens := fun i => π ⁻¹ᵁ N.U i
  let t : ∀ i, Γ(Y', j ⁻¹ᵁ U i) := fun i =>
    constFn q _ (algebraMap V K (g a))⁻¹ * (j.app (U i)).hom ((π.app (N.U i)).hom (σ.f i))
  have ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (i : N.ι), r z ∈ j ⁻¹ᵁ U i →
      gs r z (j ⁻¹ᵁ U i) (t i) =
        cst (r ≫ q) z (algebraMap V K (g a))⁻¹ * gs ((r ≫ j) ≫ π) z (N.U i) (σ.f i) := fun Z r z i hz => by
    rw [gs_mul r z _ hz, gs_constFn q _ r z hz, gs_pull r j z _ hz, gs_pull (r ≫ j) π z _ hz]
  obtain ⟨i₀, h₀⟩ := exists_chart hN (e (spMap g (IsLocalRing.closedPoint V)))
  let A : (Sp V).Opens := spMap g ⁻¹ᵁ (N.pull e).U fun _ => i₀
  have hA : A ≤ e' ⁻¹ᵁ U i₀ := fun v hv =>
    (congrArg (fun m : Sp V ⟶ X => m v ∈ N.U i₀) he').mpr (mem_pull.1 hv)
  have hA' : ξ ⁻¹ᵁ A ≤ eK ⁻¹ᵁ j ⁻¹ᵁ U i₀ := fun v hv =>
    (congrArg (fun m : Sp K ⟶ Y => m v ∈ U i₀) h₁).mpr (hA hv)
  have c₁ : ∀ b c, Y'.presheaf.map (homOfLE inf_le_left).op (t b) =
      j.appLE (U b ⊓ U c) (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) le_rfl ((π.app (N.U b ⊓ N.U c)).hom (N.g b c).val) *
        Y'.presheaf.map (homOfLE inf_le_right).op (t c) := fun b c => fn_ext fun z hz => by
    have hm : ((𝟙 _ ≫ j) ≫ π) z ∈ N.U b ⊓ N.U c := hz
    have e₁ := congrArg (gs ((𝟙 _ ≫ j) ≫ π) z _) (σ.compat b c)
    rw [gs_res _ z _ hm, gs_mul _ z _ hm, gs_res _ z _ hm] at e₁
    refine ((gs_res _ z _ hz _).trans (ht _ _ z b hz.1)).trans (Eq.trans ?_ ((gs_mul _ z _ hz _ _).trans
      (congrArg₂ (· * ·) ((gs_appLE j _ _ _ _ z hz _).trans (gs_pull (𝟙 _ ≫ j) π z (N.U b ⊓ N.U c) hm _))
        ((gs_res _ z _ hz _).trans (ht _ _ z c hz.2)))).symm)
    rw [e₁, mul_left_comm]
  have c₂ : ∀ b, IsUnit (t b) := fun b => Y'.toRingedSpace.isUnit_of_isUnit_germ _ _ fun z hz => by
    refine (congrArg IsUnit ((gs_eq (𝟙 _) z (j ⁻¹ᵁ U b) hz _).symm.trans (ht _ (𝟙 _) z b hz))).mpr
      ((isUnit_cst _ z (inv_ne_zero ha').isUnit).mul (hσ _ _ z b ?_ hz))
    have w : ((𝟙 _ ≫ j) ≫ π) ≫ f = (q ≫ ξ) ≫ spMap g := by
      rw [Category.id_comp, Category.assoc, hw, ← Category.assoc, hK.w]
    refine (congrArg (fun m : Y' ⟶ Sp R => (m z).asIdeal) w).trans ?_
    show Ideal.comap g (Ideal.comap (algebraMap V K) (q z).asIdeal) = ⊥
    rw [Ideal.eq_bot_of_prime (q z).asIdeal, Ideal.comap_bot_of_injective _ (IsFractionRing.injective V K),
      Ideal.comap_bot_of_injective _ hg]
  let u : Γ(Sp V, A) := ((spMap g).app ((N.pull e).U fun _ => i₀)).hom (ρ.s fun _ => i₀).val
  have c₃ : (ξ.appLE A (ξ ⁻¹ᵁ A) le_rfl).hom u = (eK.appLE (j ⁻¹ᵁ U i₀) (ξ ⁻¹ᵁ A) hA').hom (t i₀) := by
    refine fn_ext fun z hz => ?_
    have hm : ((𝟙 (Sp K) ≫ ξ) ≫ spMap g) z ∈ (N.pull e).U fun _ => i₀ := hz
    have k₁ := gs_appLE ξ A (ξ ⁻¹ᵁ A) le_rfl (𝟙 (Sp K)) z hz u
    have k₂ := gs_pull (𝟙 (Sp K) ≫ ξ) (spMap g) z ((N.pull e).U fun _ => i₀) hm (ρ.s fun _ => i₀).val
    have k₃ := gs_unit ((𝟙 (Sp K) ≫ ξ) ≫ spMap g) z ((N.pull e).U fun _ => i₀) hm (ρ.s fun _ => i₀)
    have k₄ := gs_appLE eK (j ⁻¹ᵁ U i₀) (ξ ⁻¹ᵁ A) hA' (𝟙 (Sp K)) z hz (t i₀)
    have k₅ := ht (Sp K) (𝟙 (Sp K) ≫ eK) z i₀ (hA' hz)
    have w : (((𝟙 (Sp K) ≫ eK) ≫ j) ≫ π) = ((𝟙 (Sp K) ≫ ξ) ≫ spMap g) ≫ e := by
      simp only [Category.id_comp, Category.assoc]
      rw [← Category.assoc, h₁, Category.assoc, he']
    rw [w, hρ (Sp K) ((𝟙 (Sp K) ≫ ξ) ≫ spMap g) z i₀ (mem_pull.1 hm), cst_spMap, cst_spMap,
      Category.assoc (𝟙 (Sp K)) eK q, h₂, Category.comp_id,
      ← _root_.mul_assoc, (mul_comm _ _).trans (hinv (Sp K) (𝟙 (Sp K)) z), _root_.one_mul] at k₅
    exact (k₁.trans (k₂.trans k₃)).trans (k₄.trans k₅).symm
  have c₄ : IsUnit u := (Units.isUnit _).map _
  have c₅ : IsLocalRing.closedPoint V ∈ A := mem_pull (F := e).2 h₀
  obtain ⟨s, hsu, -, hsr⟩ := (DvrModel.existsUnique_isUnit_appLE_eq hK hs (U := U)
    (g := fun a b => (π.app (N.U a ⊓ N.U b)).hom (N.g a b).val) (W := fun i => j ⁻¹ᵁ U i) (fun _ => rfl)
    (fun x => exists_chart hN (π x)) (fun a b => (Units.isUnit _).map _) (r := t) c₁ c₂
    he h₁ (a₀ := i₀) (A := A) c₅ hA (A' := ξ ⁻¹ᵁ A) rfl hA' c₄ c₃).exists
  have key : (π.app (N.U i)).hom (σ.f i) = constFn p (U i) (g a) * s i :=
    SecSpread.ext_generic hK (W := U i) fun z hz => by
      have e₁ := (gs_appLE j _ _ _ (𝟙 _) z hz _).symm.trans
        ((congrArg (gs (𝟙 _) z _) (hsr i)).trans (ht _ (𝟙 _) z i hz))
      simp only [Category.id_comp] at e₁
      refine (gs_pull j π z _ hz _).trans (Eq.trans ?_ ((gs_mul j z _ hz _ _).trans (congrArg₂ (· * ·)
        (gs_constFn p _ j z hz _) e₁)).symm)
      rw [show j ≫ p = q ≫ ξ from hK.w, cst_spMap, ← _root_.mul_assoc, hinv, _root_.one_mul]
  refine ⟨gs (𝟙 Y) y (U i) (s i), ?_, ?_⟩
  · rw [gs_eq (𝟙 Y) y (U i) hy]
    exact ((hsu i).map _).map _
  · refine (gs_pull (𝟙 Y) π y _ hy _).symm.trans ((congrArg (gs (𝟙 Y) y (U i)) key).trans
      ((gs_mul (𝟙 Y) y (U i) hy _ _).trans (congrArg (· * _) ((gs_constFn p (U i) (𝟙 Y) y hy _).trans ?_))))
    rw [hw, cst_spMap, Category.id_comp]
end GlobalTheory.GenericTriv
