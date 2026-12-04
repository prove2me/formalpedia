-- Prove2me | solution 1 for GlobalTheory.ZM.LocalGraph.exists_hom_near_of_graphs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:33.220556+00:00
-- url     : https://prove2.me/submissions/cf1eecac-2f5b-46ee-ad5e-8d8e088610ca

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFlaStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_a2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinatesStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_49.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwayProjectiveFormsThroughPoints
import Definitions.hex_13.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoFibreOfPullback
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomNearGoodPrimeOfGraphs
import Theorems.hex_18.hex_fb.Thm_GlobalTheory_ZM_LocalGraph_homogeneousComponent_mem_vanIdeal
import Theorems.hex_f4.hex_e4.Thm_P2M_GlobalTheory_ZM_LocalGraph_eval__eq_zero_of_forms_le_754d00dd1e86
import Theorems.hex_f2.hex_42.Thm_GlobalTheory_ZM_LocalGraph_mem_of_forall_map_mem
import Theorems.hex_77.hex_a5.Thm_GlobalTheory_ZM_LocalGraph_hom_ext_near
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_ZM_LocalGraph_map_mem_graphIdeal
import Theorems.hex_14.hex_6f.Thm_GlobalTheory_ZM_LocalGraph_fibre_graph
import Theorems.hex_2d.hex_12.Thm_GlobalTheory_ZM_LocalGraph_isIso_snd_of_fibre
import Theorems.hex_bc.hex_92.Thm_GlobalTheory_ZM_LocalGraph_ne_zero_of_point
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_30.hex_64.Thm_GlobalTheory_NearFibreIso_main
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_T_exists_projCoordRepresentation_homogeneousIdeal_flat
import Theorems.hex_d8.hex_9c.Thm_GlobalTheory_T_exists_scheme_map_of_projective_coordinates
import Theorems.hex_91.hex_69.Thm_GlobalTheory_ZM_FormsFamily_exists_away_projective_vanIdeal
import Theorems.hex_b0.hex_ac.Thm_GlobalTheory_ZM_SegreCoord_projRep_box
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_47.hex_9a.Thm_GlobalTheory_ZM_projRep_projective_ample
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.LocalGraph
open GlobalTheory.ZM.SegreCoord GlobalTheory.AbLaw.Segre
namespace GlobalTheory.ZM.LocalGraph
theorem _root_.solution : ∀ (R σ₁ σ₂ Hh : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] [Finite σ₁] [Finite σ₂] [Finite Hh] (Z₁ Z₂ : Over (Sp R)) (I₁ : Ideal (MvPolynomial σ₁ R)) (I₂ : Ideal (MvPolynomial σ₂ R)) (M₁ : LB Z₁.left) (M₂ : LB Z₂.left) (th₁ : σ₁ → M₁.Sec) (th₂ : σ₂ → M₂.Sec) (p₁ : Hh → σ₁ → R) (p₂ : Hh → σ₂ → R) (Q : Polynomial ℚ) (d : ℕ) (G : ∀ (K : Type) [Field K] (x : R →+* K), (pullback Z₁.hom (spMap x) ⟶ Z₂.left) → Prop), ProjRep I₁ Z₁.hom M₁ th₁ → ProjRep I₂ Z₂.hom M₂ th₂ → IsProper Z₁.hom → IsProper Z₂.hom → Smooth Z₁.hom → (∀ (K : Type) [Field K] (x : R →+* K) φ, G K x φ → φ ≫ Z₂.hom = pullback.snd _ _ ≫ spMap x ∧ CutBy (graphIdeal (pullback.snd Z₁.hom (spMap x)) M₁ th₁ (pullback.fst _ _) M₂ th₂ φ) Q d (fun h i => x (p₁ h i.1 * p₂ h i.2))) → DenseP {q | ∃ (K : Type) (_ : Field K) (x : R →+* K) (φ : _), RingHom.ker x = q ∧ G K x φ} → ∀ (K₀ : Type) [Field K₀] (x₀ : R →+* K₀) φ₀, G K₀ x₀ φ₀ → ∃ (f : R) (F : pullback Z₁.hom (spMap (algebraMap R (Localization.Away f))) ⟶ Z₂.left), x₀ f ≠ 0 ∧ F ≫ Z₂.hom = pullback.fst _ _ ≫ Z₁.hom ∧ ∀ (K : Type) [Field K] (x : R →+* K) φ, G K x φ → ∀ io : pullback Z₁.hom (spMap x) ⟶ pullback Z₁.hom (spMap (algebraMap R (Localization.Away f))), io ≫ pullback.fst _ _ = pullback.fst _ _ → φ = io ≫ F := by
  intro R σ₁ σ₂ Hh _ _ _ _ _ _ Z₁ Z₂ I₁ I₂ M₁ M₂ th₁ th₂ p₁ p₂ Q d G h₁ h₂ hp₁ _ hs₁ hG hD K₀ _ x₀ φ₀ hG₀
  obtain ⟨f₁, hf₁, hproj, hmap⟩ := GlobalTheory.ZM.FormsFamily.exists_away_projective_vanIdeal R (σ₁ × σ₂) Hh (fun h i => p₁ h i.1 * p₂ h i.2) Q d _ hD (by
    rintro q ⟨K, _, x, φ, hq, hx⟩
    exact ⟨K, inferInstance, x, _, hq, (hG K x φ hx).2⟩) _ ⟨K₀, inferInstance, x₀, φ₀, rfl, hG₀⟩
  rw [RingHom.mem_ker] at hf₁
  set S := Localization.Away f₁
  set a := algebraMap R S with ha
  set J := vanIdeal d (fun h (i : σ₁ × σ₂) => a (p₁ h i.1 * p₂ h i.2)) with hJ
  have hJh : ∀ F ∈ J, ∀ e, MvPolynomial.homogeneousComponent e F ∈ J := homogeneousComponent_mem_vanIdeal d _
  obtain ⟨Y, sY, N, ty, -, hY, -, hflat⟩ := GlobalTheory.T.exists_projCoordRepresentation_homogeneousIdeal_flat S _ J d hJh
  replace hflat : Flat sY := hflat fun e he => by have := hproj e he; infer_instance
  have hprop : IsProper sY := (GlobalTheory.ZM.projRep_projective_ample S _ J (Over.mk sY) N ty hY).2.1
  have sq := IsPullback.of_hasPullback Z₁.hom Z₂.hom
  generalize pullback.fst Z₁.hom Z₂.hom = p at sq
  generalize pullback.snd Z₁.hom Z₂.hom = q at sq
  have hP := projRep_box p q th₁ th₂ sq h₁ h₂
  have lift : ∀ (K : Type) [Field K] (x : R →+* K), x f₁ ≠ 0 → ∃ x' : S →+* K, x'.comp a = x := fun K _ x hx =>
    ⟨IsLocalization.Away.lift f₁ (g := x) hx.isUnit, IsLocalization.Away.lift_comp _ _⟩
  have hmap' : ∀ (K : Type) [Field K] (x : R →+* K) (x' : S →+* K), x'.comp a = x →
      J.map (MvPolynomial.map x') = vanIdeal d (fun h (i : σ₁ × σ₂) => x (p₁ h i.1 * p₂ h i.2)) := by
    rintro K _ _ x' rfl
    exact hmap K x'

  have hIJ : ∀ e ≥ d, ∀ F : MvPolynomial (σ₁ × σ₂) R, F.IsHomogeneous e →
      F ∈ graphIdeal (p ≫ Z₁.hom) M₁ th₁ p M₂ th₂ q → F ∈ J.comap (MvPolynomial.map a) := by
    intro e he F hF hm
    refine mem_of_forall_map_mem J e (fun F hF => hJh F hF e) (hproj e he) _ (hF.map a) fun r hr => ?_
    obtain ⟨n, r₀, hr₀⟩ := IsLocalization.Away.surj f₁ r
    by_contra hno
    have h0 : r₀ * f₁ = 0 := by
      refine hD _ ?_
      rintro _ ⟨K, _, x, φ, rfl, hx⟩ -
      rw [RingHom.mem_ker, map_mul]
      by_contra hne
      obtain ⟨x', hx'⟩ := lift K x (right_ne_zero_of_mul hne)
      refine hno ⟨K, inferInstance, x', fun h => left_ne_zero_of_mul hne ?_, ?_⟩
      · rw [← hx', RingHom.comp_apply, ← hr₀, map_mul, h, zero_mul]
      · rw [MvPolynomial.map_map, hx', hmap' K x x' hx']
        exact (((hG K x φ hx).2 e he).2 _ (hF.map x)).1
          (map_mem_graphIdeal sq x _ _ φ pullback.condition (hG K x φ hx).1 hm)
    have h1 : r * a f₁ ^ (n + 1) = 0 := by
      rw [pow_succ, ← _root_.mul_assoc, hr₀, ← map_mul, h0, map_zero]
    exact hr (((IsLocalization.Away.algebraMap_isUnit f₁).pow (n + 1)).mul_left_eq_zero.1 h1)
  obtain ⟨g, hg, -, hc, -⟩ := GlobalTheory.T.exists_scheme_map_of_projective_coordinates R _ _ _ Y _ (sY ≫ spMap a) _ N _ ty hP hY.1 fun T _ β y v hy hv => by
    obtain ⟨β', hβ'⟩ : ∃ β' : S →+* T, y ≫ sY = spMap β' := ⟨(Spec.preimage (y ≫ sY)).hom, (Spec.map_preimage _).symm⟩
    have hβ : β'.comp a = β := by
      rw [← Category.assoc, hβ', spc] at hy
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hy)
    obtain ⟨u, hu⟩ := hY.2.1 T β' y v hβ' hv
    refine ⟨u, eval₂_eq_zero_of_forms_le
      (GlobalTheory.ZM.ideals_homogeneous.2.1 R σ₁ σ₂ _ _ _ _ M₁ th₁ p M₂ th₂ q h₁.1 h₂.1) hIJ β v u fun F hF => ?_⟩
    have := hu _ hF
    rwa [MvPolynomial.eval₂_map, hβ] at this

  have fib : ∀ (K : Type) [Field K] (x : R →+* K) (x' : S →+* K), x'.comp a = x → ∀ φ, G K x φ →
      ∃ e : pullback Z₁.hom (spMap x) ⟶ Y, IsPullback e (pullback.snd _ _) sY (spMap x') ∧
        e ≫ g ≫ p = pullback.fst _ _ ∧ e ≫ g ≫ q = φ := by
    intro K _ x x' hx' φ hx
    refine fibre_graph h₁ h₂ sq a hY g hg (fun T _ y v => (hc T y v).1) x x' hx' _ _ φ
      (IsPullback.of_hasPullback _ _) (hG K x φ hx).1 fun T _ β v hv => ?_
    rw [hmap' K x x' hx']
    have hcut := (hG K x φ hx).2
    exact ⟨eval₂_eq_zero_of_forms_le (homogeneousComponent_mem_vanIdeal d _)
        (fun e he F hF h => ((hcut e he).2 F hF).2 h) β v hv,
      eval₂_eq_zero_of_forms_le (GlobalTheory.ZM.ideals_homogeneous.2.1 K σ₁ σ₂ _ _ _ _ M₁ th₁ _ M₂ th₂ φ h₁.1 h₂.1)
        (fun e he F hF h => ((hcut e he).2 F hF).1 h) β v hv⟩
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : Y ⟶ pullback Z₁.hom (spMap a), ψ ≫ pullback.fst _ _ = g ≫ p ∧
      ψ ≫ pullback.snd _ _ = sY := ⟨pullback.lift (g ≫ p) sY (by rw [Category.assoc, hg]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨x₀', hx₀'⟩ := lift K₀ x₀ hf₁
  obtain ⟨e₀, pb₀, he₀, -⟩ := fib K₀ x₀ x₀' hx₀' φ₀ hG₀
  have hψ : IsProper ψ := by
    have : IsProper (ψ ≫ pullback.snd _ _) := hψ₂ ▸ hprop
    exact IsProper.of_comp ψ (pullback.snd _ _)
  obtain ⟨f₂, hf₂, hiso⟩ := GlobalTheory.NearFibreIso.main S Y _ (pullback.snd Z₁.hom (spMap a)) ψ K₀ x₀' inferInstance inferInstance hψ
    (hψ₂ ▸ hflat) (by
      refine isIso_snd_of_fibre ψ _ _ e₀ (pullback.snd _ _) (hψ₂ ▸ pb₀) ?_
      refine IsPullback.of_right ?_ (by rw [Category.assoc, hψ₂, pb₀.w]) (IsPullback.of_hasPullback Z₁.hom (spMap a))
      rw [Category.assoc, hψ₁, he₀, spc, hx₀']
      exact IsPullback.of_hasPullback _ _)
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f₁ f₂
  set S' := Localization.Away (f₁ * r)
  have hu : IsUnit (algebraMap R S' f₁ * algebraMap R S' r) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : S →+* S', c₁.comp a = algebraMap R S' :=
    ⟨IsLocalization.Away.lift f₁ (isUnit_of_mul_isUnit_left hu), IsLocalization.Away.lift_comp _ _⟩
  have hu₂ : IsUnit (c₁ f₂) := by
    have := isUnit_of_mul_isUnit_right hu
    rw [← hc₁, RingHom.comp_apply, ← hr, map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Localization.Away f₂ →+* S', c₂.comp (algebraMap S _) = c₁ :=
    ⟨IsLocalization.Away.lift f₂ hu₂, IsLocalization.Away.lift_comp _ _⟩
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : pullback Z₁.hom (spMap (algebraMap R S')) ⟶ pullback Z₁.hom (spMap a),
      j ≫ pullback.fst _ _ = pullback.fst _ _ ∧ j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap c₁ :=
    ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap c₁)
      (by rw [Category.assoc, spc, hc₁, pullback.condition]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨u, hu₁⟩ : ∃ u : pullback Z₁.hom (spMap (algebraMap R S')) ⟶
      pullback (pullback.snd Z₁.hom (spMap a)) (spMap (algebraMap S (Localization.Away f₂))),
      u ≫ pullback.fst _ _ = j :=
    ⟨pullback.lift j (pullback.snd _ _ ≫ spMap c₂) (by rw [Category.assoc, spc, hc₂, hj₂]), pullback.lift_fst _ _ _⟩
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : pullback (pullback.snd Z₁.hom (spMap a)) (spMap (algebraMap S (Localization.Away f₂))) ⟶ Y,
      t ≫ ψ = pullback.fst _ _ ∧ ∀ (V : Scheme.{0}) (e : V ⟶ Y) (k : V ⟶ _), e ≫ ψ = k ≫ pullback.fst _ _ → e = k ≫ t := by
    refine ⟨inv (pullback.snd ψ (pullback.fst _ _)) ≫ pullback.fst _ _, ?_, fun V e k h => ?_⟩
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
    · rw [← pullback.lift_snd e k h, Category.assoc, IsIso.hom_inv_id_assoc, pullback.lift_fst]
  have hxr : x₀ r ≠ 0 := by
    rw [← hx₀', RingHom.comp_apply, ← hr, map_mul, map_pow]
    refine mul_ne_zero hf₂ (pow_ne_zero _ ?_)
    rwa [← hx₀'] at hf₁
  refine ⟨f₁ * r, u ≫ t ≫ g ≫ q, by rw [map_mul]; exact mul_ne_zero hf₁ hxr, ?_, fun K _ x φ hx io hio => ?_⟩
  · simp only [Category.assoc]
    rw [← sq.w, ← Category.assoc g, ← hψ₁, Category.assoc, reassoc_of% ht₁, reassoc_of% hu₁, reassoc_of% hj₁]
  · refine hom_ext_near _ _ fun w => ⟨_, 𝟙 _, inferInstance, ⟨w, rfl⟩, ?_⟩
    have hne := ne_zero_of_point x (f₁ * r) w (pullback.snd _ _) (io ≫ pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition, ← pullback.condition, reassoc_of% hio])
    rw [map_mul] at hne
    obtain ⟨x', hx'⟩ := lift K x (left_ne_zero_of_mul hne)
    obtain ⟨e, -, he₁, he₂⟩ := fib K x x' hx' φ hx
    have : IsOpenImmersion (spMap a) := inferInstanceAs (IsOpenImmersion (spMap (algebraMap R (Localization.Away f₁))))
    have h3 := ht₂ _ e (io ≫ u) (by
      rw [← cancel_mono (pullback.fst Z₁.hom (spMap a))]
      simp only [Category.assoc]
      rw [hψ₁, he₁, reassoc_of% hu₁, hj₁, hio])
    rw [← he₂, h3]
    simp only [Category.assoc]
end GlobalTheory.ZM.LocalGraph
