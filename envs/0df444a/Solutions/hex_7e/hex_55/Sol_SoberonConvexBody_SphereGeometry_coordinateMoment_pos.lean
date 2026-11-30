-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.coordinateMoment_pos
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:34:38.113362+00:00
-- url     : https://prove2.me/submissions/7a2c1330-c126-4692-a79e-8eb99b76d02a

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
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
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem _root_.solution (I : Finset (Fin 4)) :
    0 < coordinateMoment I  := by
  unfold coordinateMoment
  have hc : Continuous (fun u : UnitSphere => absCoordinateProduct I u) := by
    unfold absCoordinateProduct; fun_prop
  have : IsFiniteMeasure sphereVolume := inferInstanceAs (IsFiniteMeasure ((volume : Measure V).toSphere))
  refine (integral_pos_iff_support_of_nonneg (fun u => by exact Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2 ?_
  have ae : ∀ᵐ u : UnitSphere ∂ sphereVolume, u ∈ Function.support (fun u => absCoordinateProduct I u) := by
    have : ∀ᵐ u : UnitSphere ∂ sphereVolume, ∀ i : Fin 4, (u : V) i ≠ 0 := ae_all_iff.2 aux_null
    filter_upwards [this] with u hu
    exact Finset.prod_ne_zero_iff.2 (fun i _ => abs_ne_zero.2 (hu i))
  have h0 : sphereVolume (Function.support (fun u => absCoordinateProduct I u))ᶜ = 0 := ae
  have hu : sphereVolume Set.univ ≠ 0 := by
    unfold sphereVolume
    rw [Measure.toSphere_apply_univ]
    refine mul_ne_zero (by simp) ?_
    exact (Metric.measure_ball_pos volume (0:V) one_pos).ne'
  refine pos_iff_ne_zero.2 (fun h => hu ?_)
  have : sphereVolume Set.univ ≤ sphereVolume (Function.support (fun u => absCoordinateProduct I u))
      + sphereVolume (Function.support (fun u => absCoordinateProduct I u))ᶜ := by
    rw [← Set.union_compl_self (Function.support (fun u => absCoordinateProduct I u))]
    exact measure_union_le _ _
  rw [h, h0, add_zero] at this
  exact le_antisymm this bot_le

