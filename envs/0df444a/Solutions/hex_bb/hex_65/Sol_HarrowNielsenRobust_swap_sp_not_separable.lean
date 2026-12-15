-- Prove2me | solution 1 for HarrowNielsenRobust.swap_sp_not_separable
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:13:10.610012+00:00
-- url     : https://prove2.me/submissions/bbfe3183-2b4c-493a-9372-fa3628d75a41

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma swap_conj_apply {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix (n × n) (n × n) ℂ)
    (p q : n × n) : (swapMat n * X * (swapMat n)ᴴ) p q = X (p.2, p.1) (q.2, q.1) := by
  have h : ∀ p r : n × n, swapMat n p r = if r = (p.2, p.1) then 1 else 0 := by
    intro p r
    simp only [swapMat]
    congr 1
    apply propext
    obtain ⟨p1, p2⟩ := p; obtain ⟨r1, r2⟩ := r
    simp [Prod.ext_iff, eq_comm, and_comm]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h]

lemma swap_conj_eq {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix (n × n) (n × n) ℂ) :
    adU (swapMat n) X = X.submatrix Prod.swap Prod.swap := by
  ext p q
  exact swap_conj_apply X p q

lemma conj_single_apply {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) (r s p q : m) :
    (M * Matrix.single r s (1 : ℂ) * Mᴴ) p q = M p r * star (M q s) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution (d : ℕ) (hd : 2 ≤ d) :
    IsSP (adU (swapMat (Fin d))) ∧ ¬ IsSeparableOp (adU (swapMat (Fin d))) := by
  constructor
  · refine ⟨⟨MatrixMap.conj_isCompletelyPositive _, fun X => ?_⟩, fun ρ hρ => ?_⟩
    · change (adU (swapMat (Fin d)) X).trace = X.trace
      rw [swap_conj_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Equiv.sum_comp (Equiv.prodComm _ _) (fun x => X x x)
    · obtain ⟨N, P, Q, hPQ, rfl⟩ := hρ.2
      refine ⟨N, Q, P, fun j => ⟨(hPQ j).2, (hPQ j).1⟩, ?_⟩
      rw [swap_conj_eq]
      ext p q
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  · rintro ⟨N, K, L, hKL⟩
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hz : ∀ j, K j i0 i0 * L j i1 i0 = 0 := by
      have h := congrFun (congrFun (hKL (Matrix.single (i0, i0) (i0, i0) 1)) (i0, i1)) (i0, i1)
      rw [show adU (swapMat (Fin d)) (Matrix.single (i0, i0) (i0, i0) 1) (i0, i1) (i0, i1) = 0 by
        rw [swap_conj_eq]
        simp [i0, i1, Fin.ext_iff]] at h
      simp only [Matrix.sum_apply, conj_single_apply, Matrix.kroneckerMap_apply] at h
      have h' : ∑ j, ((Complex.normSq (K j i0 i0 * L j i1 i0) : ℝ) : ℂ) = 0 := by
        rw [h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_eq_conj_mul_self, mul_comm]
        rfl
      rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero,
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)] at h'
      exact fun j => Complex.normSq_eq_zero.mp (h' j (Finset.mem_univ j))
    have h := congrFun (congrFun (hKL (Matrix.single (i0, i0) (i1, i0) 1)) (i0, i0)) (i0, i1)
    rw [show adU (swapMat (Fin d)) (Matrix.single (i0, i0) (i1, i0) 1) (i0, i0) (i0, i1) = 1 by
      rw [swap_conj_eq]
      simp] at h
    simp only [Matrix.sum_apply, conj_single_apply, Matrix.kroneckerMap_apply] at h
    have : ∀ j, K j i0 i0 * L j i0 i0 * star (K j i0 i1 * L j i1 i0) = 0 := by
      intro j
      rcases mul_eq_zero.mp (hz j) with h0 | h0 <;> simp [h0]
    simp only [this, Finset.sum_const_zero] at h
    exact one_ne_zero h
