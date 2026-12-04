-- Prove2me | solution 1 for SLQSolv.OpenNotClosed.eq_7_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:49:49.059489+00:00
-- url     : https://prove2.me/submissions/16d04a49-6e73-4967-a770-6c124664018e

import Mathlib
import Definitions.hex_23.hex_fc.Def_SLQSolv_OpenNotClosed_Examples

open MeasureTheory Set Filter Topology
open scoped NNReal Matrix

namespace SLQSolv.OpenNotClosed

lemma pinv_apply_eq_zero {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) (y : W) (hy : ∀ x, inner ℝ (L x) y = 0) :
    HarmonicGames.Decomposition.pinv L y = 0 := by
  unfold HarmonicGames.Decomposition.pinv
  have : (LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype)).orthogonalProjectionOnto y = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    exact hy _
  simp [this]

lemma riccatiRhs_ex71 {Ω : Type*} (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0) :
    riccatiRhs (ex71 (Ω := Ω)) P s = 0 := by
  set p := P s 0 0
  have hK : gainK (ex71 (Ω := Ω)) P s = !![p; p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gainK, ex71, Matrix.mul_apply, Fin.sum_univ_succ, p]
  have hS : sigmaR (ex71 (Ω := Ω)) P s = !![p, -p; -p, p] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaR, ex71, Matrix.mul_apply, Fin.sum_univ_succ, p]
  have hz : mpinv (sigmaR (ex71 (Ω := Ω)) P s) * gainK (ex71 (Ω := Ω)) P s = 0 := by
    rw [hS, hK]
    have key : mpinv !![p, -p; -p, p] *ᵥ ![p, p] = 0 := by
      have h0 : HarmonicGames.Decomposition.pinv (Matrix.toEuclideanLin !![p, -p; -p, p])
          (WithLp.toLp 2 ![p, p]) = 0 := by
        apply pinv_apply_eq_zero
        intro x
        simp [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_succ, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        ring
      have h1 : Matrix.toEuclideanLin (mpinv !![p, -p; -p, p]) (WithLp.toLp 2 ![p, p]) = 0 := by
        rw [mpinv, LinearEquiv.apply_symm_apply]; exact h0
      rw [Matrix.toEuclideanLin_apply] at h1
      simpa using congrArg WithLp.ofLp h1
    ext i j
    fin_cases j
    have := congrFun key i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using this
  simp only [riccatiRhs]
  rw [Matrix.mul_assoc (gainK _ P s)ᵀ, hz]
  simp [ex71]

lemma gainK_ex71_one {Ω : Type*} (s : ℝ≥0) :
    gainK (ex71 (Ω := Ω)) (fun _ => 1) s = !![1; 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gainK, ex71, Matrix.mul_apply]

lemma sigmaR_ex71_one {Ω : Type*} (s : ℝ≥0) :
    sigmaR (ex71 (Ω := Ω)) (fun _ => 1) s = !![1, -1; -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaR, ex71, Matrix.mul_apply]

lemma range_gainK_ex71_one {Ω : Type*} (s : ℝ≥0) :
    LinearMap.range (Matrix.mulVecLin (gainK (ex71 (Ω := Ω)) (fun _ => 1) s))
      = Submodule.span ℝ {![1, 1]} := by
  rw [gainK_ex71_one]
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y 0, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rintro ⟨c, rfl⟩
    refine ⟨![c], ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

lemma range_sigmaR_ex71_one {Ω : Type*} (s : ℝ≥0) :
    LinearMap.range (Matrix.mulVecLin (sigmaR (ex71 (Ω := Ω)) (fun _ => 1) s))
      = Submodule.span ℝ {![1, -1]} := by
  rw [sigmaR_ex71_one]
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y 0 - y 1, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · rintro ⟨c, rfl⟩
    refine ⟨![c, 0], ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end SLQSolv.OpenNotClosed

open SLQSolv.OpenNotClosed in
theorem solution {Ω : Type*} (t : ℝ≥0) (ht : t < 1) :
    (∀ (P : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ≥0), riccatiRhs (ex71 (Ω := Ω)) P s = 0) ∧
    (∀ P, IsRiccatiSolOn (ex71 (Ω := Ω)) t P → ∀ s, t ≤ s → s ≤ 1 → P s = 1) ∧
    IsRiccatiSolOn (ex71 (Ω := Ω)) t (fun _ => 1) ∧
    (∀ s, LinearMap.range (Matrix.mulVecLin (gainK (ex71 (Ω := Ω)) (fun _ => 1) s))
      = Submodule.span ℝ {![1, 1]}) ∧
    (∀ s, LinearMap.range (Matrix.mulVecLin (sigmaR (ex71 (Ω := Ω)) (fun _ => 1) s))
      = Submodule.span ℝ {![1, -1]}) ∧
    ¬ IsRegularOn (ex71 (Ω := Ω)) t (fun _ => 1) := by
  refine ⟨riccatiRhs_ex71, ?_, ?_, range_gainK_ex71_one, range_sigmaR_ex71_one, ?_⟩
  · intro P h s hts hs1
    ext i j
    fin_cases i; fin_cases j
    have := h.eq s hts hs1 0 0
    simp only [riccatiRhs_ex71, Matrix.zero_apply, MeasureTheory.integral_zero] at this
    simpa [ex71] using this
  · refine ⟨continuousOn_const, fun _ _ _ => Matrix.isSymm_one, ?_, ?_⟩
    · intro i j; simp [riccatiRhs_ex71]
    · intro s _ _ i j
      simp only [riccatiRhs_ex71, Matrix.zero_apply, MeasureTheory.integral_zero]
      simp [ex71]
  · rintro ⟨_, hrange, _, _⟩
    have hne : (volume.restrict (Icc (t : ℝ) (ex71 (Ω := Ω)).T)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      simp [ex71]
      exact_mod_cast ht
    haveI := ae_neBot.mpr hne
    obtain ⟨s, hs⟩ := hrange.exists
    rw [range_gainK_ex71_one, range_sigmaR_ex71_one] at hs
    have hv := hs (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith
