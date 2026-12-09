-- Prove2me | solution 1 for UnitalMIP.tensorPow_maxEnt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T21:56:31.061762+00:00
-- url     : https://prove2.me/submissions/59929991-78d1-45f0-a323-8370165a1d5a

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open scoped Matrix MatrixOrder ComplexOrder

namespace UnitalMIP

/-- Tensor powers use pairs of register assignments; this equivalence lets one instead sum over
one assignment to the pair of local indices in each copy. -/
def piProdEquiv (ι α β : Type) : (ι → α) × (ι → β) ≃ (ι → α × β) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv p := by cases p; rfl
  right_inv f := by funext i; simp

/-- Matrix multiplication acts copywise on the regrouped tensor power. -/
theorem tensorPow_mul {dA dB : Type} [Fintype dA] [Fintype dB]
    (ψ χ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) :
    tensorPow (ψ * χ) n = tensorPow ψ n * tensorPow χ n := by
  classical
  ext p r
  simp only [tensorPow, Matrix.mul_apply]
  calc
    (∏ i, ∑ q, ψ (p.1 i, p.2 i) q * χ q (r.1 i, r.2 i)) =
        ∑ f : Fin n → dA × dB, ∏ i,
          ψ (p.1 i, p.2 i) (f i) * χ (f i) (r.1 i, r.2 i) := Fintype.prod_sum _
    _ = ∑ q : (Fin n → dA) × (Fin n → dB), ∏ i,
          ψ (p.1 i, p.2 i) (q.1 i, q.2 i) * χ (q.1 i, q.2 i) (r.1 i, r.2 i) := by
      symm
      exact Fintype.sum_equiv (piProdEquiv (Fin n) dA dB) _ _ (fun _ => rfl)
    _ = ∑ q : (Fin n → dA) × (Fin n → dB),
          (∏ i, ψ (p.1 i, p.2 i) (q.1 i, q.2 i)) *
            (∏ i, χ (q.1 i, q.2 i) (r.1 i, r.2 i)) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.prod_mul_distrib]

/-- The adjoint of a tensor power is the tensor power of the adjoint. -/
theorem tensorPow_conjTranspose {dA dB : Type}
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) :
    (tensorPow ψ n)ᴴ = tensorPow ψᴴ n := by
  classical
  ext p q
  simp [tensorPow, Matrix.conjTranspose_apply]

/-- Transposition acts copywise on the regrouped tensor power. -/
theorem tensorPow_transpose {dA dB : Type}
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) :
    (tensorPow ψ n)ᵀ = tensorPow ψᵀ n := by
  ext p q
  rfl

/-- The trace of a regrouped tensor power is the corresponding power of the trace. -/
theorem tensorPow_trace {dA dB : Type} [Fintype dA] [Fintype dB]
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) :
    (tensorPow ψ n).trace = ψ.trace ^ n := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, tensorPow]
  calc
    (∑ p : (Fin n → dA) × (Fin n → dB),
        ∏ i, ψ (p.1 i, p.2 i) (p.1 i, p.2 i)) =
        ∑ f : Fin n → dA × dB, ∏ i, ψ (f i) (f i) := by
      exact Fintype.sum_equiv (piProdEquiv (Fin n) dA dB) _ _ (fun _ => rfl)
    _ = ∏ i : Fin n, ∑ q : dA × dB, ψ q q :=
      (Fintype.prod_sum (fun _ (q : dA × dB) => ψ q q)).symm
    _ = (∏ i : Fin n, ψ.trace) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    _ = ψ.trace ^ n := by simp

/-- Tensor powers preserve positive semidefiniteness. -/
theorem tensorPow_posSemidef {dA dB : Type} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {ψ : Matrix (dA × dB) (dA × dB) ℂ}
    (hψ : ψ.PosSemidef) (n : ℕ) : (tensorPow ψ n).PosSemidef := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hψ.nonneg
  rw [tensorPow_mul, Matrix.star_eq_conjTranspose, ← tensorPow_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self (tensorPow R n)

/-- A tensor power of a maximally entangled operator is the maximally entangled operator on the
space of register assignments. -/
theorem tensorPow_maxEnt (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    tensorPow (maxEnt ι) n = maxEnt (Fin n → ι) := by
  classical
  ext p q
  by_cases h : ∀ i, p.1 i = p.2 i ∧ q.1 i = q.2 i
  · have hp : p.1 = p.2 := funext fun i => (h i).1
    have hq : q.1 = q.2 := funext fun i => (h i).2
    simp [tensorPow, maxEnt, hp, hq, ← inv_pow]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hout : ¬(p.1 = p.2 ∧ q.1 = q.2) := by
      rintro ⟨hp, hq⟩
      exact hi ⟨congrFun hp i, congrFun hq i⟩
    simp only [tensorPow, maxEnt, Matrix.of_apply, hout, if_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Tensor powers preserve density operators. -/
theorem tensorPow_isDensityMatrix {dA dB : Type} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {ψ : Matrix (dA × dB) (dA × dB) ℂ}
    (hψ : QAlgorithms.IsDensityMatrix ψ) (n : ℕ) :
    QAlgorithms.IsDensityMatrix (tensorPow ψ n) := by
  refine ⟨tensorPow_posSemidef hψ.1 n, ?_⟩
  rw [tensorPow_trace, hψ.2, one_pow]

end UnitalMIP

/-- The maximally entangled operator on the `n`-fold register algebra is the `n`-th tensor power of
the one-copy maximally entangled operator: `tensorPow (maxEnt ι) n = maxEnt (Fin n → ι)`. -/
theorem solution (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    UnitalMIP.tensorPow (UnitalMIP.maxEnt ι) n = UnitalMIP.maxEnt (Fin n → ι) :=
  UnitalMIP.tensorPow_maxEnt ι n
