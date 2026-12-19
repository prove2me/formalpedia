-- Prove2me | solution 1 for Gram.MatrixProof.diagonal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:39:45.669734+00:00
-- url     : https://prove2.me/submissions/6a7c8c15-b7ca-45b4-bb68-cdfb64505522

import Mathlib
import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
set_option autoImplicit false
open Gram.MatrixProof
open Finset

namespace GdiagAux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem key (A : Matrix I I ℝ) (hA : A.IsHermitian) :
    ∃ b : I → I → ℝ, ∃ l : I → ℝ,
      (∀ j k, ∑ i, b j i * b k i = if j = k then 1 else 0) ∧
      (∀ x y : I → ℝ, ∑ j, (∑ i, b j i * x i) * (∑ i, b j i * y i) = ∑ i, x i * y i) ∧
      (∀ j i, ∑ k, A i k * b j k = l j * b j i) := by
  refine ⟨fun j i => hA.eigenvectorBasis j i, fun j => hA.eigenvalues j, ?_, ?_, ?_⟩
  · intro j k
    have := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [mul_comm] using this
  · intro x y
    have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [mul_comm] using this
  · intro j i
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simpa [Matrix.mulVec, dotProduct] using this


end GdiagAux
namespace Gram.MatrixProof
variable {I : Type} [Fintype I] [DecidableEq I]
theorem main {A : Mat I} (ha : PSD A) :
    ∃ (U : Mat I) (l : I → ℝ), Orth U ∧ (∀ i, 0 ≤ l i) ∧
      ∀ x, bil A x x = rad l (act U x) := by
  have hH : (Matrix.of A).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, ha.1 i j]
  obtain ⟨b, l, hO, hP, hE⟩ := GdiagAux.key (Matrix.of A) hH
  have hE' : ∀ j i, ∑ k, A i k * b j k = l j * b j i := hE
  have hdot : ∀ (j : I) (x : I → ℝ), act b x j = ∑ i, b j i * x i := fun j x => rfl
  have hrec : ∀ (x : I → ℝ) (i : I), x i = ∑ j, (∑ k, b j k * x k) * b j i := by
    intro x i
    have := hP x (Pi.single i 1)
    simp [Pi.single_apply] at this
    rw [← this]
  refine ⟨b, l, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    simp only [Gram.dot, hdot]
    exact hP x y
  · intro x y
    simp only [Gram.dot, back]
    have : ∀ i, (∑ j, x j * b j i) * (∑ k, y k * b k i)
        = ∑ j, ∑ k, x j * y k * (b j i * b k i) := by
      intro i
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hO]
    simp
  · intro j
    have h1 : l j = bil A (b j) (b j) := by
      have h2 : bil A (b j) (b j) = ∑ i, b j i * (l j * b j i) := by
        unfold bil act Gram.dot
        refine Finset.sum_congr rfl fun i _ => ?_
        show b j i * (∑ k, A i k * b j k) = _
        rw [hE']
      have h3 := hO j j
      rw [h2]
      calc l j = l j * ∑ i, b j i * b j i := by rw [h3]; simp
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; exact ha.2 _
  · intro x
    unfold bil rad
    simp only [Gram.dot, act, hdot]
    set c : I → ℝ := fun j => ∑ k, b j k * x k with hc
    have hAx : ∀ i, ∑ k, A i k * x k = ∑ j, c j * (l j * b j i) := by
      intro i
      calc ∑ k, A i k * x k
          = ∑ k, A i k * ∑ j, c j * b j k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← hrec x k]
        _ = ∑ k, ∑ j, c j * (A i k * b j k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, ∑ k, c j * (A i k * b j k) := Finset.sum_comm
        _ = ∑ j, c j * (l j * b j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, hE']
    have : ∀ i, x i * ∑ k, A i k * x k = ∑ j, l j * c j * (x i * b j i) := by
      intro i
      rw [hAx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    have : ∑ i, x i * b j i = c j := by
      rw [hc]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
end Gram.MatrixProof

theorem solution {I : Type} [Fintype I] [DecidableEq I] {A : Gram.MatrixProof.Mat I}
    (ha : Gram.MatrixProof.PSD A) :
    ∃ (U : Gram.MatrixProof.Mat I) (l : I → ℝ), Gram.MatrixProof.Orth U ∧ (∀ i, 0 ≤ l i) ∧
      ∀ x, Gram.MatrixProof.bil A x x = Gram.rad l (Gram.MatrixProof.act U x) :=
  Gram.MatrixProof.main ha

