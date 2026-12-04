-- Prove2me | solution 1 for GlobalTheory.ZM.GraphMor.exists_hom_of_graphs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:52:26.45877+00:00
-- url     : https://prove2.me/submissions/db3ea474-ab27-4c5b-8eac-5a9e7d68fa13

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_91.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFlatProjectiveThroughPointsGoodFibresStatement
import Definitions.hex_cf.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjRepGraphSegreCoordinatesFibreStatement
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_59.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionAndGeometricallyConnect
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_02.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyMorphismFromVeryDenseGraphs
import Theorems.hex_8e.hex_77.Thm_GlobalTheory_ZM_GraphMor_spMap_comp_hom
import Theorems.hex_97.hex_67.Thm_GlobalTheory_ZM_GraphMor_exists_chart_two
import Theorems.hex_7e.hex_01.Thm_GlobalTheory_ZM_GraphMor_exists_coord_field
import Theorems.hex_cb.hex_33.Thm_GlobalTheory_ZM_GraphMor_hom_ext_chart
import Theorems.hex_55.hex_06.Thm_GlobalTheory_ZM_GraphMor_exists_common_field
import Theorems.hex_2a.hex_11.Thm_GlobalTheory_ZM_GraphMor_smooth_of_veryDense
import Theorems.hex_2c.hex_35.Thm_GlobalTheory_ZM_GraphMor_dense_of_veryDense
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_ZM_GraphMor_exists_pair
import Theorems.hex_98.hex_6e.Thm_GlobalTheory_ZM_GraphMor_mem_of_components
import Theorems.hex_8b.hex_4b.Thm_GlobalTheory_ZM_GraphMor_eval_eq_zero_of_mem_idealOf
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_34.hex_72.Thm_GlobalTheory_T_exists_flat_projective_through_points_goodFibres
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_T_projRep_graph_segre_coordinates_fibre
import Theorems.hex_95.hex_50.Thm_GlobalTheory_VeryDenseFibres_spMap_apply_asIdeal
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_62.hex_e0.Thm_GlobalTheory_ZM_DenseFib_mem_idealOf_of_dense
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_ZM_RepMap_exists_map_of_coord
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_d7.hex_41.Thm_GlobalTheory_ZM_SegreCoord_segre_coordinates
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_47.hex_9a.Thm_GlobalTheory_ZM_projRep_projective_ample
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.GraphMor
namespace GlobalTheory.ZM.GraphMor
theorem _root_.solution : ∀ (R σ₁ σ₂ Hh : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] [Finite σ₁] [Finite σ₂] [Finite Hh] (Z₁ Z₂ : Over (Sp R)) (I₁ : Ideal (MvPolynomial σ₁ R)) (I₂ : Ideal (MvPolynomial σ₂ R)) (M₁ : LB Z₁.left) (M₂ : LB Z₂.left) (th₁ : σ₁ → M₁.Sec) (th₂ : σ₂ → M₂.Sec) (p₁ : Hh → σ₁ → R) (p₂ : Hh → σ₂ → R) (Q : Polynomial ℚ) (d : ℕ) (G : ∀ (K : Type) [Field K] (x : R →+* K), (pullback Z₁.hom (spMap x) ⟶ Z₂.left) → Prop), ProjRep I₁ Z₁.hom M₁ th₁ → ProjRep I₂ Z₂.hom M₂ th₂ → IsProper Z₁.hom → IsProper Z₂.hom → Smooth Z₁.hom → (∀ (K : Type) [Field K] (x : R →+* K) f, G K x f → f ≫ Z₂.hom = pullback.snd _ _ ≫ spMap x ∧ CutBy (graphIdeal (pullback.snd Z₁.hom (spMap x)) M₁ th₁ (pullback.fst _ _) M₂ th₂ f) Q d (fun h i => x (p₁ h i.1 * p₂ h i.2))) → VeryDense {q | ∃ (K : Type) (_ : Field K) (x : R →+* K) (f : _), RingHom.ker x = q ∧ G K x f} → ∃ F : Z₁ ⟶ Z₂, ∀ (K : Type) [Field K] (x : R →+* K) f, G K x f → f = pullback.fst _ _ ≫ F.left := by
  intro R σ₁ σ₂ Hh _ _ _ _ _ _ Z₁ Z₂ I₁ I₂ M₁ M₂ th₁ th₂ p₁ p₂ Q d G h₁ h₂ hp₁ hp₂ hsm hG hP
  obtain ⟨Γ', M, th, hΓ, -, hflat, hlfp, hfib⟩ := GlobalTheory.T.exists_flat_projective_through_points_goodFibres R (σ₁ × σ₂) Hh
    (fun h i => p₁ h i.1 * p₂ h i.2) Q d
    (fun K _ x I => ∃ f, G K x f ∧
      I = graphIdeal (pullback.snd Z₁.hom (spMap x)) M₁ th₁ (pullback.fst _ _) M₂ th₂ f)
    (by
      rintro K _ x _ ⟨f, hf, rfl⟩
      exact ⟨ideals_homogeneous.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ h₁.1 h₂.1, (hG K x f hf).2⟩)
    (fun q r hq hr => by
      obtain ⟨p, ⟨K, _, x, f, hx, hf⟩, hp⟩ := hP q r hq hr
      exact ⟨p, ⟨K, _, x, _, hx, f, hf, rfl⟩, hp⟩)
  have hpr : IsProper Γ'.hom := (projRep_projective_ample R _ _ Γ' M th hΓ).2.1

  have good : ∀ (K : Type) [Field K] (x : R →+* K) f, G K x f → ∃ φ : pullback Z₁.hom (spMap x) ⟶ Γ'.left,
      IsPullback φ (pullback.snd _ _) Γ'.hom (spMap x) ∧
      ∀ (T : Type) [CommRing T] (y : Sp T ⟶ pullback Z₁.hom (spMap x)) (v₁ : σ₁ → T) (v₂ : σ₂ → T),
        SecCoord M₁ th₁ (y ≫ pullback.fst _ _) v₁ → SecCoord M₂ th₂ (y ≫ f) v₂ →
        SecCoord M th (y ≫ φ) (fun i => v₁ i.1 * v₂ i.2) := by
    intro K _ x f hf
    obtain ⟨N, ty, hN, hc⟩ := GlobalTheory.T.projRep_graph_segre_coordinates_fibre R K σ₁ σ₂ x I₁ I₂ Z₁ Z₂ M₁ M₂ th₁ th₂ _ (pullback.snd _ _)
      (pullback.fst _ _) f h₁ h₂ (IsPullback.of_hasPullback _ _) (hG K x f hf).1
    obtain ⟨φ, hφ, -, hφc⟩ := hfib K x _ _ _ N ty ⟨f, hf, rfl⟩ hN
    exact ⟨φ, hφ, fun T _ y v₁ v₂ e₁ e₂ => (hφc T y _).1 (hc T y v₁ v₂ e₁ e₂)⟩
  have hsmΓ : Smooth Γ'.hom := smooth_of_veryDense Γ'.hom hP (by
    rintro _ ⟨K, _, x, f, rfl, hf⟩
    obtain ⟨φ, hφ, -⟩ := good K x f hf
    refine ⟨K, _, x, rfl, ?_⟩
    rw [← hφ.isoPullback_inv_snd]
    infer_instance)
  have hred : IsReduced Γ'.left := GlobalTheory.isReduced_of_smooth_of_isReduced Γ'.hom
  obtain ⟨I₃, M₃, th₃, h₃', hseg⟩ := SegreCoord.segre_coordinates R σ₁ σ₂ I₁ I₂ Z₁ Z₂ M₁ M₂ th₁ th₂ h₁ h₂
  have h₃ := ideals_homogeneous.2.2 R _ _ _ _ _ _ h₃'
  have w₁ : (fst Z₁ Z₂).left ≫ Z₁.hom = (Z₁ ⊗ Z₂).hom := Over.w _
  have w₂ : (snd Z₁ Z₂).left ≫ Z₂.hom = (Z₁ ⊗ Z₂).hom := Over.w _

  have hle : idealOf (Z₁ ⊗ Z₂).hom M₃ th₃ (𝟙 _) ≤ idealOf Γ'.hom M th (𝟙 _) := fun F hF => by
    refine mem_of_components fun e => ?_
    refine DenseFib.mem_idealOf_of_dense R _ _ _ M th _ _ e hred hflat hlfp hΓ.1 (dense_of_veryDense hP)
      (MvPolynomial.homogeneousComponent_isHomogeneous e F) ?_
    intro K' _ _ β y v hy hβ hv
    have hF' := ideals_homogeneous.1 R _ _ _ _ _ _ _ h₃.1 F hF e
    obtain ⟨K, _, x, f, hx, hf⟩ := hβ ⟨(default : PrimeSpectrum K'), rfl⟩
    rw [VeryDenseFibres.spMap_apply_asIdeal] at hx
    obtain ⟨L, _, a, b, hab⟩ := exists_common_field x β hx
    obtain ⟨φ, hφ, hc⟩ := good K x f hf
    have hw : (spMap a ≫ y) ≫ Γ'.hom = spMap b ≫ spMap x := by rw [Category.assoc, hy, hab]
    let z := hφ.lift _ _ hw
    obtain ⟨v₁, hv₁⟩ := exists_coord_field h₁.1 th₁ (z ≫ pullback.fst _ _)
    obtain ⟨v₂, hv₂⟩ := exists_coord_field h₂.1 th₂ (z ≫ f)
    have hz := hc L z v₁ v₂ hv₁ hv₂
    rw [hφ.lift_fst] at hz
    obtain ⟨u, hu⟩ := Coord.unique hΓ.1 hz (Coord.baseChange hv a)
    obtain ⟨c, g₁, g₂⟩ := exists_pair Z₁ Z₂ (pullback.fst _ _) f (pullback.condition.trans (hG K x f hf).1.symm)
    have hs := Coord.scale (hseg L (z ≫ c) v₁ v₂ (by rwa [Category.assoc, g₁]) (by rwa [Category.assoc, g₂])) u
    have hb : (z ≫ c) ≫ (Z₁ ⊗ Z₂).hom = spMap (a.comp β) := by
      rw [spMap_comp_hom, hab, ← w₁, Category.assoc, reassoc_of% g₁, pullback.condition, hφ.lift_snd_assoc]
    have h0 := eval_eq_zero_of_mem_idealOf hF' hb hs
    apply a.injective
    rw [map_zero, MvPolynomial.eval₂_comp_left, ← h0]
    congr 1
    exact funext hu
  obtain ⟨g, hg, -, hgc, -⟩ := RepMap.exists_map_of_coord R _ _ _ _ _ Γ'.hom M₃ M th₃ th h₃ hΓ.1
    (fun T _ β y v hy hv => ⟨(hΓ.2.1 T β y v hy hv).1, fun F hF => eval_eq_zero_of_mem_idealOf (hle hF) hy hv⟩)
  have fib : ∀ (K : Type) [Field K] (x : R →+* K) f, G K x f → ∃ φ : pullback Z₁.hom (spMap x) ⟶ Γ'.left,
      IsPullback φ (pullback.snd _ _) Γ'.hom (spMap x) ∧ φ ≫ g ≫ (fst Z₁ Z₂).left = pullback.fst _ _ ∧
      φ ≫ g ≫ (snd Z₁ Z₂).left = f := by
    intro K _ x f hf
    obtain ⟨φ, hφ, hc⟩ := good K x f hf
    obtain ⟨c, g₁, g₂⟩ := exists_pair Z₁ Z₂ (pullback.fst _ _) f (pullback.condition.trans (hG K x f hf).1.symm)
    have e : φ ≫ g = c := hom_ext_chart _ _ fun t => by
      obtain ⟨A, _, y, hy, v₁, v₂, ht, hv₁, hv₂⟩ := exists_chart_two h₁.1 h₂.1 th₁ th₂ (pullback.fst _ _) f t
      refine ⟨_, y, hy, ht, ?_⟩
      have c₁ := (hgc A _ _).1 (hc A y v₁ v₂ hv₁ hv₂)
      have c₂ := hseg A (y ≫ c) v₁ v₂ (by rwa [Category.assoc, g₁]) (by rwa [Category.assoc, g₂])
      obtain ⟨β, hβ⟩ := RepUniq.exists_spMap ((y ≫ c) ≫ (Z₁ ⊗ Z₂).hom)
      obtain ⟨k₁, k₂⟩ := h₃.2.1 A β _ _ hβ c₂
      rw [← Category.assoc]
      refine (h₃.2.2 A β _ k₁ k₂).unique ⟨?_, c₁⟩ ⟨hβ, c₂⟩
      rw [← hβ, Category.assoc, hg, Category.assoc, hφ.w, Category.assoc, ← w₁, reassoc_of% g₁, pullback.condition]
    exact ⟨φ, hφ, by rw [reassoc_of% e, g₁], by rw [reassoc_of% e, g₂]⟩
  have hπ : (g ≫ (fst Z₁ Z₂).left) ≫ Z₁.hom = Γ'.hom := by rw [Category.assoc, w₁, hg]
  have hππ : IsProper ((g ≫ (fst Z₁ Z₂).left) ≫ Z₁.hom) := hπ ▸ hpr
  have hiso : IsIso (g ≫ (fst Z₁ Z₂).left) := DenseFibreIso.main R _ _ Z₁.hom _ _ hP hp₁ inferInstance
    (IsProper.of_comp _ Z₁.hom) (hπ ▸ hflat) (by
      rintro _ ⟨K, _, x, f, rfl, hf⟩
      obtain ⟨φ, hφ, e₁, -⟩ := fib K x f hf
      refine ⟨K, _, x, rfl, ?_⟩
      have hq : IsPullback φ (𝟙 _) (g ≫ (fst Z₁ Z₂).left) (pullback.fst Z₁.hom (spMap x)) :=
        IsPullback.of_bot (by rwa [Category.id_comp, hπ]) (by rw [e₁, Category.id_comp])
          (IsPullback.of_hasPullback Z₁.hom (spMap x))
      rw [← hq.isoPullback_inv_snd]
      infer_instance)
  refine ⟨Over.homMk (inv (g ≫ (fst Z₁ Z₂).left) ≫ g ≫ (snd Z₁ Z₂).left) ?_, fun K _ x f hf => ?_⟩
  · rw [Category.assoc, Category.assoc, w₂, hg, ← hπ, IsIso.inv_hom_id_assoc]
  · obtain ⟨φ, -, e₁, e₂⟩ := fib K x f hf
    change f = pullback.fst _ _ ≫ inv (g ≫ (fst Z₁ Z₂).left) ≫ g ≫ (snd Z₁ Z₂).left
    rw [← e₁, Category.assoc, IsIso.hom_inv_id_assoc, e₂]
end GlobalTheory.ZM.GraphMor
