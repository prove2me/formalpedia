-- Prove2me | solution 1 for NullConeGravity.gaussian_cap_summable_iff_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:11:17.065146+00:00
-- url     : https://prove2.me/submissions/54a98781-62b1-464a-9041-559bde2698d4

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity

open NormedSpace

private theorem columns_summable_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ι ℂ H)
    (T V : H →L[ℂ] H) (left_inverse : V * T = 1) :
    (Summable fun i => ‖T (e i)‖ ^ 2) ↔ FiniteDimensional ℂ H := by
  classical
  constructor
  · intro h
    have finite_index : Finite ι := by
      by_contra hi
      letI : Infinite ι := not_finite_iff_infinite.mp hi
      have dominates (i : ι) : 1 ≤ ‖V‖ ^ 2 * ‖T (e i)‖ ^ 2 := by
        have hnorm := V.le_opNorm (T (e i))
        have he : V (T (e i)) = e i := by
          simpa only [mul_apply_eq_comp, ContinuousLinearMap.one_apply] using
            congrArg (fun B : H →L[ℂ] H => B (e i)) left_inverse
        rw [he, e.orthonormal.norm_eq_one] at hnorm
        simpa only [one_pow, mul_pow] using
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hnorm 2)
      have hconst : Summable (fun _ : ι => (1 : ℝ)) :=
        Summable.of_nonneg_of_le (fun _ => zero_le_one) dominates (h.mul_left _)
      exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hconst)
    let := Fintype.ofFinite ι
    exact Module.Finite.of_basis e.toOrthonormalBasis.toBasis
  · intro hd
    let := hd
    let : Finite ι := e.orthonormal.linearIndependent.finite
    exact Summable.of_finite

theorem solution {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : HilbertBasis ι ℂ H) (s : H →L[ℂ] H)
    (_hs : IsSelfAdjoint s) (center width : ℝ) (_hw : 0 < width)
    (U : H →ₗᵢ[ℂ] K) :
    let W := (-(1 / 2) : ℝ) • s
    let G := (-(1 / (4 * width ^ 2)) : ℝ) •
      (s - center • (1 : H →L[ℂ] H)) ^ 2
    (Summable fun i => ‖U (exp W (exp G (e i)))‖ ^ 2) ↔ FiniteDimensional ℂ H := by
  intro W G
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  simp only [LinearIsometry.norm_map]
  apply columns_summable_iff e (exp W * exp G) (exp (-G) * exp (-W))
  have cancel (a : H →L[ℂ] H) : exp (-a) * exp a = 1 := by
    rw [← exp_add_of_commute (Commute.refl a).neg_left, neg_add_cancel, exp_zero]
  calc
    (exp (-G) * exp (-W)) * (exp W * exp G) =
        exp (-G) * ((exp (-W) * exp W) * exp G) := by simp only [mul_assoc]
    _ = 1 := by rw [cancel, one_mul, cancel]
