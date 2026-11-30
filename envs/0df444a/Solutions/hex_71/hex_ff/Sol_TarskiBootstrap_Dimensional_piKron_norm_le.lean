-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.piKron_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:57:37.060246+00:00
-- url     : https://prove2.me/submissions/9af9f611-ed49-4af4-8e57-1764641b1a34

import Mathlib

open scoped Matrix

namespace PiKronAux

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- Tensor product of a family of square matrices. -/
def kron (M : ι → Matrix S S ℝ) : Matrix (ι → S) (ι → S) ℝ := fun f g => ∏ j, M j (f j) (g j)

lemma kron_mul (M N : ι → Matrix S S ℝ) : kron M * kron N = kron (fun j => M j * N j) := by
  ext f g
  simp only [kron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun j a => M j (f j) a * N j a (g j)), Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib]

lemma kron_one : kron (fun _ : ι => (1 : Matrix S S ℝ)) = 1 := by
  ext f g
  simp only [kron, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext h')

lemma mulVec_sq_le (A : Matrix S S ℝ) (y : S → ℝ) :
    ∑ x, (A *ᵥ y) x ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ s, y s ^ 2 := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 y)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  simpa using h2

/-- The single-site operator acting by `A` at site `a`. -/
def site (a : ι) (A : Matrix S S ℝ) : ι → Matrix S S ℝ := fun j => if j = a then A else 1

lemma site_entry (a : ι) (A : Matrix S S ℝ) (x s : S) (r r' : {j // j ≠ a} → S) :
    kron (site a A) ((Equiv.piSplitAt a (fun _ => S)).symm (x, r))
      ((Equiv.piSplitAt a (fun _ => S)).symm (s, r')) = A x s * if r = r' then 1 else 0 := by
  simp only [kron, site]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
  congr 1
  · simp [Equiv.piSplitAt_symm_apply]
  · have : ∀ j : {j // j ≠ a}, (if (j : ι) = a then A else 1)
        ((Equiv.piSplitAt a (fun _ => S)).symm (x, r) j)
        ((Equiv.piSplitAt a (fun _ => S)).symm (s, r') j) = if r j = r' j then 1 else 0 := by
      intro j
      simp [Equiv.piSplitAt_symm_apply, j.2, Matrix.one_apply]
    rw [Finset.prod_congr rfl (fun j _ => this j), Fintype.prod_boole]
    by_cases h : r = r'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (funext h')

lemma site_norm_le (a : ι) (A : Matrix S S ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (kron (site a A))‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  set e := Equiv.piSplitAt a (fun _ : ι => S)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM]
  set y : ({j // j ≠ a} → S) → S → ℝ := fun r s => z (e.symm (s, r)) with hy
  have hentry : ∀ (x s : S) (r r' : {j // j ≠ a} → S), kron (site a A) (e.symm (x, r))
      (e.symm (s, r')) = A x s * if r = r' then 1 else 0 := site_entry a A
  have hval : ∀ x r, (kron (site a A) *ᵥ z.ofLp) (e.symm (x, r)) = (A *ᵥ y r) x := by
    intro x r
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [hentry, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq]
    simp [hy]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hval]
  calc ∑ r, ∑ x, (A *ᵥ y r) x ^ 2
      ≤ ∑ r, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ s, y r s ^ 2 :=
        Finset.sum_le_sum fun r _ => mulVec_sq_le A (y r)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ g, z g ^ 2 := by
        rw [← Finset.mul_sum, ← e.symm.sum_comp (fun g => z g ^ 2), Fintype.sum_prod_type,
          Finset.sum_comm]

lemma restrict_norm_le (M : ι → Matrix S S ℝ) (s : Finset ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (kron (fun j => if j ∈ s then M j else 1))‖ ≤
      ∏ j ∈ s, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M j)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false, Finset.prod_empty]
    rw [kron_one, map_one]
    exact ContinuousLinearMap.norm_id_le
  | insert a s ha ih =>
    have hdec : kron (fun j => if j ∈ insert a s then M j else 1) =
        kron (site a (M a)) * kron (fun j => if j ∈ s then M j else 1) := by
      rw [kron_mul]
      congr 1
      funext j
      simp only [site, Finset.mem_insert]
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]
    rw [hdec, map_mul, Finset.prod_insert ha]
    calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (kron (site a (M a)))‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (kron (fun j => if j ∈ s then M j else 1))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := mul_le_mul (site_norm_le a (M a)) ih (norm_nonneg _) (norm_nonneg _)

end PiKronAux

open PiKronAux in
theorem solution {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (M : ι → Matrix S S ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fun f g => ∏ j, M j (f j) (g j)) : Matrix (ι → S) (ι → S) ℝ)‖ ≤
      ∏ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M j)‖ := by
  have h := restrict_norm_le M Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  exact h
