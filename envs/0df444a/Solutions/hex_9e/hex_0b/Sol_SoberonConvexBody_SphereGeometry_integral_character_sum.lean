-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_character_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:34:40.20857+00:00
-- url     : https://prove2.me/submissions/1ef850c1-80c0-4986-8061-e7cc4a3e5d40

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Mathlib.Tactic

section
open MeasureTheory Set SoberonConvexBody SoberonConvexBody.SphereGeometry
open scoped Pointwise

theorem aux_mp (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by
  have hm : Measurable (sphereMap e) := (sphereMap e).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have key : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' s)) = e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨sphereMap e u, hu, rfl⟩, ?_⟩
      simp
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨(sphereMap e).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply e.injective
      simpa using h
  rw [key]
  refine (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb ?_ _
  exact e.toHomeomorph.measurableEmbedding

theorem aux_odd (e : V ≃ₗᵢ[ℝ] V) (f : UnitSphere → ℝ) (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have h1 := (aux_mp e).integral_comp (sphereMap e).measurableEmbedding f
  rw [integral_congr_ae h, integral_neg] at h1
  linarith

theorem aux_null (i : Fin 4) : ∀ᵐ u : UnitSphere ∂ sphereVolume, (u : V) i ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hs : MeasurableSet {u : UnitSphere | (u : V) i = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs]
  have : volume (Ioo (0:ℝ) 1 • (Subtype.val '' {u : UnitSphere | (u : V) i = 0})) = 0 := by
    refine measure_mono_null (t := (coordinateKernel i : Set V)) ?_ ?_
    · rintro x ⟨r, _, y, ⟨u, hu, rfl⟩, rfl⟩
      show (r • (u : V)) i = 0
      have hu' : (u : V) i = 0 := hu
      simp [hu']
    · refine Measure.addHaar_submodule volume _ ?_
      intro h
      have : (EuclideanSpace.single i (1:ℝ) : V) ∈ coordinateKernel i := by rw [h]; trivial
      have : (EuclideanSpace.single i (1:ℝ) : V) i = 0 := this
      simp at this
  rw [this, mul_zero]
theorem aux_closedSign_neg (x : ℝ) (hx : x ≠ 0) : closedSign (-x) = -closedSign x := by
  unfold closedSign
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_pos (by linarith : (0:ℝ) ≤ -x), if_neg (not_le.2 h)]; ring
  · rw [if_neg (by linarith : ¬ (0:ℝ) ≤ -x), if_pos h.le]

theorem aux_char_flip (I : Finset (Fin 4)) (i : Fin 4) :
    ∀ᵐ u : UnitSphere ∂ sphereVolume, coordinateCharacter I (sphereMap (coordinateReflection i) u)
      = (if i ∈ I then -1 else 1) * coordinateCharacter I u := by
  filter_upwards [aux_null i] with u hu
  unfold coordinateCharacter
  have hpt : ∀ j ∈ I, closedSign ((sphereMap (coordinateReflection i) u : V) j)
      = (if j = i then (-1:ℝ) else 1) * closedSign ((u : V) j) := by
    intro j _
    have : (sphereMap (coordinateReflection i) u : V) j = if j = i then -(u : V) j else (u : V) j := by
      simp [coordinateReflection]
    rw [this]
    split_ifs with h
    · subst h; rw [aux_closedSign_neg _ hu]; ring
    · ring
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq']

theorem aux_coord (i j : Fin 4) (u : UnitSphere) :
    (sphereMap (coordinateReflection i) u : V) j = (if j = i then (-1:ℝ) else 1) * (u : V) j := by
  have : (sphereMap (coordinateReflection i) u : V) j = if j = i then -(u : V) j else (u : V) j := by
    simp [coordinateReflection]
  rw [this]; split_ifs <;> ring
open SoberonConvexBody.Tensors in
theorem aux_integrable (I : Finset (Fin 4)) (f : UnitSphere → ℝ) (hf : Continuous f) :
    Integrable (fun u => coordinateCharacter I u * f u) sphereVolume := by
  have : IsFiniteMeasure sphereVolume := inferInstanceAs (IsFiniteMeasure ((volume : Measure V).toSphere))
  have hi : Integrable f sphereVolume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hi.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall (fun u => ?_))
  · refine Measurable.aestronglyMeasurable ?_
    unfold coordinateCharacter
    refine Finset.measurable_prod _ (fun i _ => ?_)
    unfold closedSign
    refine Measurable.ite ?_ measurable_const measurable_const
    have : Continuous (fun u : UnitSphere => (u : V) i) := by fun_prop
    exact measurableSet_le measurable_const this.measurable
  · rw [Real.norm_eq_abs, abs_coordinateCharacter]

theorem aux_mono (I : Finset (Fin 4)) {n : ℕ} (m : Fin n → Fin 4)
    (h : (Function.Injective m ∧ Finset.univ.image m = I) ∨
      (¬ (Function.Injective m ∧ Finset.univ.image m = I) ∧
        ∃ i, Odd ((if i ∈ I then 1 else 0) + (Finset.univ.filter (fun t => m t = i)).card))) :
    (∫ u : UnitSphere, coordinateCharacter I u * ∏ t, (u : V) (m t) ∂sphereVolume)
      = if Function.Injective m ∧ Finset.univ.image m = I then coordinateMoment I else 0 := by
  rcases h with h | ⟨hn, i, hi⟩
  · rw [if_pos h]
    unfold coordinateMoment
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    have : ∏ t, (u : V) (m t) = ∏ i ∈ I, (u : V) i := by
      rw [← h.2, Finset.prod_image (fun a _ b _ e => h.1 e)]
    simp only [this, coordinateCharacter, absCoordinateProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    unfold closedSign
    split_ifs with hx
    · rw [one_mul, abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.1 hx)]; ring
  · rw [if_neg hn]
    refine aux_odd (coordinateReflection i) _ ?_
    filter_upwards [aux_char_flip I i] with u hu
    rw [hu]
    simp only [aux_coord]
    rw [Finset.prod_mul_distrib]
    have : (∏ t, (if m t = i then (-1:ℝ) else 1)) = (-1)^(Finset.univ.filter (fun t => m t = i)).card := by
      rw [Finset.prod_ite]; simp
    rw [this]
    have hs : (if i ∈ I then (-1:ℝ) else 1) * (-1)^(Finset.univ.filter (fun t => m t = i)).card = -1 := by
      have : (if i ∈ I then (-1:ℝ) else 1) = (-1)^(if i ∈ I then 1 else 0) := by split_ifs <;> simp
      rw [this, ← pow_add, hi.neg_one_pow]
    linear_combination (coordinateCharacter I u * ∏ t, (u : V) (m t)) * hs
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem _root_.solution {J : Type*} (s : Finset J)
    (I : Finset (Fin 4)) (f : J -> UnitSphere -> Real)
    (hf : ∀ j ∈ s, Continuous (f j)) :
    (∫ u : UnitSphere, coordinateCharacter I u * (∑ j ∈ s, f j u)
      ∂sphereVolume) =
      ∑ j ∈ s, ∫ u : UnitSphere, coordinateCharacter I u * f j u
        ∂sphereVolume  := by
  simp only [Finset.mul_sum]
  exact integral_finset_sum _ (fun j hj => aux_integrable I _ (hf j hj))

