-- Prove2me | solution 1 for CPDETrial.argmax_unique
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:21:50.94686+00:00
-- url     : https://prove2.me/submissions/c0fdc661-b1c1-4c54-90a9-7f2db2498363

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace Matrix

theorem w14_cpde_null {M : ℕ} (mu : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : S.PosDef) (i j : Fin M) (hij : i ≠ j) :
    ∀ᵐ x ∂(multivariateGaussian mu S), x i ≠ x j := by
  set v : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single i 1 - EuclideanSpace.single j 1 with hv
  have hvne : v ≠ 0 := by
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin M) => w i) h
    simp [hv, hij] at this
  set L : StrongDual ℝ (EuclideanSpace ℝ (Fin M)) := innerSL ℝ v with hL
  have hLx : ∀ x : EuclideanSpace ℝ (Fin M), L x = x i - x j := by
    intro x
    simp [hL, hv, EuclideanSpace.inner_single_left]
  have hvar : Var[L; multivariateGaussian mu S] = v ⬝ᵥ S *ᵥ v := by
    rw [← covarianceBilin_multivariateGaussian (μ := mu) hS.posSemidef v v,
      covarianceBilin_self IsGaussian.memLp_two_id]
    rfl
  have hpos : 0 < v ⬝ᵥ S *ᵥ v := by
    have := hS.dotProduct_mulVec_pos (x := (v : Fin M → ℝ)) (by
      intro h; apply hvne; ext k; exact congrFun h k)
    simpa using this
  have hmap := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian mu S) L
  have hne : (Var[L; multivariateGaussian mu S]).toNNReal ≠ 0 := by
    rw [hvar]; simpa using hpos
  have := nullSingletonClass_gaussianReal (μ := (multivariateGaussian mu S)[L]) hne
  have h0 : (multivariateGaussian mu S).map L {0} = 0 := by
    rw [hmap]; exact measure_singleton 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h0
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro x hx
  have hx' : x i = x j := by simpa using hx
  simp [hLx, hx']

theorem solution {M : ℕ} (hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (mu0 : Fin M → ℝ)
    (Sig0 : Matrix (Fin M) (Fin M) ℝ) (hSig0 : Sig0.PosDef)
    (θ : Ω → EuclideanSpace ℝ (Fin M))
    (hlaw : P.map θ = multivariateGaussian (WithLp.toLp 2 mu0) Sig0) :
    ∀ᵐ ω ∂P, ∃ i, ∀ j, j ≠ i → θ ω j < θ ω i := by
  have hae : AEMeasurable θ P := by
    apply AEMeasurable.of_map_ne_zero
    rw [hlaw]
    exact IsProbabilityMeasure.ne_zero _
  have hall : ∀ᵐ x ∂(multivariateGaussian (WithLp.toLp 2 mu0) Sig0),
      ∀ i j : Fin M, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun x h => absurd hij h)
    · filter_upwards [w14_cpde_null (WithLp.toLp 2 mu0) Sig0 hSig0 i j hij] with x hx _ using hx
  rw [← hlaw] at hall
  filter_upwards [ae_of_ae_map hae hall] with ω hω
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun k => θ ω k)
  exact ⟨i, fun j hj => lt_of_le_of_ne (hi j) (hω j i hj)⟩
