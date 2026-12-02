-- Prove2me | solution 1 for GlobalTheory.exists_conjLinear_of_gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:47.276423+00:00
-- url     : https://prove2.me/submissions/9ce53a04-72ba-4ce8-9492-bfcabc915fe8

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

private noncomputable def ccomb {M : Type} [AddCommGroup M] [Module ℂ M] {I : Type}
    (b : I → M) : (I →₀ ℂ) →ₗ⋆[ℂ] M where
  toFun c := c.sum fun i x => star x • b i
  map_add' c d := by
    rw [Finsupp.sum_add_index']
    · intro i; simp
    · intro i x y; rw [star_add, add_smul]
  map_smul' r c := by
    rw [Finsupp.sum_smul_index' (by intro i; simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [smul_smul, smul_eq_mul, star_mul', starRingEnd_apply]

theorem solution :
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
      (M : Type) [AddCommGroup M] [Module ℂ M] (N : M → M → ℂ)
      (I : Type) (a : I → W) (b : I → M),
      (∀ p p' q, N (p + p') q = N p q + N p' q) →
      (∀ (c : ℂ) p q, N (c • p) q = c * N p q) →
      (∀ p q, N q p = star (N p q)) →
      (∀ p, N p p = 0 → p = 0) →
      Submodule.span ℂ (Set.range a) = ⊤ →
      (∀ i j, N (b j) (b i) = ⟪a j, a i⟫_ℂ) →
      ∃ Jm : W →ₗ⋆[ℂ] M, (∀ i, Jm (a i) = b i) ∧
        ∀ ξ η, N (Jm η) (Jm ξ) = ⟪η, ξ⟫_ℂ := by
  classical
  intro W _ _ M _ _ N I a b hAdd hSmul hStar hAniso hSpan hGram
  let T := Finsupp.linearCombination ℂ a
  let S := ccomb b
  have h0 (q : M) : N 0 q = 0 := by
    simpa only [zero_smul, zero_mul] using hSmul 0 (0 : M) q
  have h0r (p : M) : N p 0 = 0 := by
    rw [hStar 0 p, h0, star_zero]
  have hAr (p q q' : M) : N p (q + q') = N p q + N p q' := by
    rw [hStar (q + q') p, hAdd, star_add, ← hStar q p, ← hStar q' p]
  have hSr (c : ℂ) (p q : M) : N p (c • q) = star c * N p q := by
    rw [hStar (c • q) p, hSmul, star_mul', ← hStar q p]
  have hSingle (i : I) (c : ℂ) : S (Finsupp.single i c) = star c • b i := by
    simp [S, ccomb, Finsupp.sum_single_index]
  have hForm (c d : I →₀ ℂ) : N (S c) (S d) = ⟪T c, T d⟫_ℂ := by
    induction c using Finsupp.induction_linear with
    | zero => simp [h0]
    | add c c' hc hc' => simp only [map_add, hAdd, inner_add_left, hc, hc']
    | single i x =>
      induction d using Finsupp.induction_linear with
      | zero => simp [h0r]
      | add d d' hd hd' => simp only [map_add, hAr, inner_add_right, hd, hd']
      | single k y =>
        simp only [hSingle, T, Finsupp.linearCombination_single, hSmul, hSr,
          star_star, inner_smul_left, inner_smul_right, hGram, starRingEnd_apply]
        exact mul_left_comm _ _ _
  have hSurj : Function.Surjective T :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination ℂ).mp hSpan
  have hKer : LinearMap.ker T ≤ LinearMap.ker S := by
    intro c hc
    apply hAniso
    rw [hForm, LinearMap.mem_ker.mp hc, inner_zero_left]
  let J := ((LinearMap.ker T).liftQ S hKer).comp
    (T.quotKerEquivOfSurjective hSurj).symm.toLinearMap
  have hJT (c : I →₀ ℂ) : J (T c) = S c := by
    simp [J, LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  refine ⟨J, ?_, ?_⟩
  · intro i
    simpa [T, hSingle] using hJT (Finsupp.single i 1)
  · intro ξ η
    obtain ⟨c, rfl⟩ := hSurj η
    obtain ⟨d, rfl⟩ := hSurj ξ
    rw [hJT, hJT]
    exact hForm c d

#print axioms solution
