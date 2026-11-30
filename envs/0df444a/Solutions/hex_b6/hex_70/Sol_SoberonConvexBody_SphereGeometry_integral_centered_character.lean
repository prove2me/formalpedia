-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_centered_character
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:36:15.687431+00:00
-- url     : https://prove2.me/submissions/d0f1b60e-db16-4389-8bc8-09fa1fe26832

import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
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
noncomputable def aux_basis (q : Fin 4 → V) (hq : SoberonConvexBody.Tensors.IsONFrame q) : OrthonormalBasis (Fin 4) ℝ V :=
  OrthonormalBasis.mk (v := q) (orthonormal_iff_ite.2 hq)
    (by
      have h : Orthonormal ℝ q := orthonormal_iff_ite.2 hq
      rw [h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])

end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.SphereGeometry
theorem _root_.solution (q : Fin 4 -> V) (hq : Tensors.IsONFrame q)
    (I : Walsh4.Index) (hI : I.Nonempty) :
    (∫ u : UnitSphere, Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V)
      ∂ sphereVolume) = 0  := by
  set e := (aux_basis q hq).repr.symm with he
  have heq : ∀ i, e (EuclideanSpace.single i 1) = q i := by
    intro i
    rw [he, OrthonormalBasis.repr_symm_single]
    simp [aux_basis]
  have hpt : ∀ u : UnitSphere, SoberonConvexBody.Cells.signCharacter ⟨ q, fun _ => 0 ⟩ I (u : V)
      = coordinateCharacter I (sphereMap e.symm u) := by
    intro u
    unfold SoberonConvexBody.Cells.signCharacter SoberonConvexBody.Walsh4.char SoberonConvexBody.Walsh4.charZ coordinateCharacter
    push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : (sphereMap e.symm u : V) i = inner ℝ (u : V) (q i) := by
      rw [sphereMap_coe, ← heq i]
      conv_rhs => rw [← e.symm.inner_map_map, e.symm_apply_apply]
      simp [EuclideanSpace.inner_single_right]
    rw [this]
    simp only [SoberonConvexBody.Cells.pattern, closedSign, not_lt, decide_eq_true_eq]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    (aux_mp e.symm).integral_comp (sphereMap _).measurableEmbedding]
  obtain ⟨i, hi⟩ := hI
  refine aux_odd (coordinateReflection i) _ ?_
  filter_upwards [aux_char_flip I i] with u hu
  rw [hu, if_pos hi]; ring

