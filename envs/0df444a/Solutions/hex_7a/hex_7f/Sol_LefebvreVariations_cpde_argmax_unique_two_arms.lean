-- Prove2me | solution 1 for LefebvreVariations.cpde_argmax_unique_two_arms
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:18:19.255633+00:00
-- url     : https://prove2.me/submissions/22eed4a8-9a23-4dcb-bd62-19f4b15a66f4

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (mu0 : Fin 2 → ℝ)
    (Sig0 : Matrix (Fin 2) (Fin 2) ℝ) (hSig0 : Sig0.PosDef)
    (θ : Ω → EuclideanSpace ℝ (Fin 2))
    (hlaw : P.map θ = multivariateGaussian (WithLp.toLp 2 mu0) Sig0) :
    ∀ᵐ ω ∂P, ∃ i, ∀ j, j ≠ i → θ ω j < θ ω i := by
  set μG := multivariateGaussian (WithLp.toLp 2 mu0) Sig0 with hμG
  have hθ : AEMeasurable θ P := by
    by_contra h
    have h0 := Measure.map_of_not_aemeasurable h
    rw [hlaw] at h0
    have : μG Set.univ = 1 := measure_univ
    rw [h0] at this; simp at this
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 with hu
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ u with hL
  have hLx : ∀ x : EuclideanSpace ℝ (Fin 2), L x = x 0 - x 1 := by
    intro x
    simp [hL, hu, inner_sub_left, EuclideanSpace.inner_single_left]
  have hvar : Var[L; μG] = (u : Fin 2 → ℝ) ⬝ᵥ Sig0 *ᵥ (u : Fin 2 → ℝ) := by
    have h1 := covarianceBilin_self (μ := μG) IsGaussian.memLp_two_id u
    rw [covarianceBilin_multivariateGaussian hSig0.posSemidef] at h1
    rw [show (L : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x => inner ℝ u x from rfl]
    exact h1.symm
  have hu0 : (u : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hu] at this
  have hpos : 0 < Var[L; μG] := by
    rw [hvar]
    have := hSig0.dotProduct_mulVec_pos hu0
    simpa using this
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μG) L
  have hv : (Var[L; μG]).toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le.mpr hpos]
  haveI := nullSingletonClass_gaussianReal (μ := μG[L]) hv
  have hzero : P {ω | θ ω 0 = θ ω 1} = 0 := by
    have hset : {ω | θ ω 0 = θ ω 1} = θ ⁻¹' (L ⁻¹' {0}) := by
      ext ω; simp [hLx, sub_eq_zero]
    rw [hset, ← Measure.map_apply_of_aemeasurable hθ (measurableSet_singleton 0 |>.preimage L.continuous.measurable), hlaw,
      ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap]
    exact measure_singleton 0
  have hae : ∀ᵐ ω ∂P, θ ω 0 ≠ θ ω 1 := by
    rw [ae_iff]; simpa using hzero
  filter_upwards [hae] with ω h
  rcases lt_or_gt_of_ne h with h' | h'
  · refine ⟨1, fun j hj => ?_⟩
    fin_cases j
    · exact h'
    · exact absurd rfl hj
  · refine ⟨0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h'
