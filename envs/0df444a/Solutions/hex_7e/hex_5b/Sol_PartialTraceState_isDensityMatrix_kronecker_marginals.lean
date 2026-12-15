-- Prove2me | solution 1 for PartialTraceState.isDensityMatrix_kronecker_marginals
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:50:33.558273+00:00
-- url     : https://prove2.me/submissions/941101fd-3372-443c-97c1-2a0ee401788b

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

namespace PTHelpers

open scoped Kronecker ComplexOrder Matrix
open QAlgorithms

variable {A B : Type*} [Fintype A] [Fintype B]

theorem trace_traceRight (M : Matrix (A × B) (A × B) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [traceRight, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

theorem trace_traceLeft (M : Matrix (A × B) (A × B) ℂ) :
    (traceLeft M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, traceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem posSemidef_traceRight {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (traceRight M).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext j k
    simp only [Matrix.conjTranspose_apply, traceRight, Matrix.of_apply, star_sum]
    exact Finset.sum_congr rfl fun b _ => congrFun (congrFun hM.isHermitian (j, b)) (k, b)
  · intro x
    have hterm : ∀ b : B, star (fun ab : A × B => if ab.2 = b then x ab.1 else 0)
          ⬝ᵥ (M *ᵥ fun ab : A × B => if ab.2 = b then x ab.1 else 0)
        = ∑ j : A, ∑ k : A, star (x j) * (M (j, b) (k, b) * x k) := by
      intro b
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, apply_ite,
        star_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hleft : star x ⬝ᵥ (traceRight M *ᵥ x)
        = ∑ j : A, ∑ k : A, ∑ b : B, star (x j) * (M (j, b) (k, b) * x k) := by
      simp only [dotProduct, Matrix.mulVec, traceRight, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
    rw [hleft, Finset.sum_comm]
    have hswap : ∀ k : A, ∑ j : A, ∑ b : B, star (x j) * (M (j, b) (k, b) * x k)
        = ∑ b : B, ∑ j : A, star (x j) * (M (j, b) (k, b) * x k) := fun k => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun b _ => ?_
    have hb := hM.dotProduct_mulVec_nonneg (fun ab : A × B => if ab.2 = b then x ab.1 else 0)
    rw [hterm b] at hb
    calc (0:ℂ) ≤ ∑ j : A, ∑ k : A, star (x j) * (M (j, b) (k, b) * x k) := hb
      _ = ∑ k : A, ∑ j : A, star (x j) * (M (j, b) (k, b) * x k) := Finset.sum_comm

theorem traceLeft_eq_traceRight_swap (M : Matrix (A × B) (A × B) ℂ) :
    traceLeft M = traceRight (M.submatrix Prod.swap Prod.swap) := by
  ext j k
  simp [traceLeft, traceRight, Matrix.submatrix_apply]

theorem posSemidef_traceLeft {M : Matrix (A × B) (A × B) ℂ} (hM : M.PosSemidef) :
    (traceLeft M).PosSemidef := by
  rw [traceLeft_eq_traceRight_swap]
  refine posSemidef_traceRight ?_
  have := (Matrix.posSemidef_submatrix_equiv (M := M) (Equiv.prodComm B A)).mpr hM
  simpa using this

end PTHelpers


theorem solution {A B : Type*} [Fintype A] [Fintype B]
    {M : Matrix (A × B) (A × B) ℂ} (hM : IsDensityMatrix M) :
    IsDensityMatrix (traceRight M ⊗ₖ traceLeft M) := by
  refine ⟨(PTHelpers.posSemidef_traceRight hM.1).kronecker
    (PTHelpers.posSemidef_traceLeft hM.1), ?_⟩
  rw [Matrix.trace_kronecker, PTHelpers.trace_traceRight, PTHelpers.trace_traceLeft, hM.2,
    one_mul]
