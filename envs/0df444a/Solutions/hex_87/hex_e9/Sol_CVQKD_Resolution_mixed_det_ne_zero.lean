-- Prove2me | solution 1 for CVQKD.Resolution.mixed_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:28.776032+00:00
-- url     : https://prove2.me/submissions/8ac584a9-1061-4869-a2c0-67d67020e55c

import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_57.hex_cf.Thm_CVQKD_Fock_summable_mixed_kernelCoeff

noncomputable section

section
open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

private theorem hasSum_poly (p : Polynomial ℂ) :
    HasSum (fun k : ℕ => p.coeff k) (p.eval 1) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := p.support) (fun k hk => (show p.coeff k = 0 by
      simpa only [Polynomial.mem_support_iff, not_not] using hk))
  simpa [Polynomial.eval_eq_sum, Polynomial.sum] using h
end CVQKD.Resolution
end

open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem solution (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    (1 - A.conjTranspose * B).det ≠ 0 := by
  let T := (A.conjTranspose * B).trace
  let D := (A.conjTranspose * B).det
  let p : Polynomial ℂ := 1 - Polynomial.C T * Polynomial.X + Polynomial.C D * Polynomial.X ^ 2
  have hp : (p : PowerSeries ℂ) = quadratic T D := by simp [p, quadratic]
  have hq : HasSum (fun k => PowerSeries.coeff k (quadratic T D)) (1 - T + D) := by
    simpa only [← hp, Polynomial.coeff_coe, p, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, one_pow, mul_one] using hasSum_poly p
  have hs := (summable_mixed_kernelCoeff 1 (by omega) A B hA hB).hasSum
  have he := hasSum_sum_range_mul_of_summable_norm hq.summable.norm hs.summable.norm
  rw [hq.tsum_eq, hs.tsum_eq] at he
  have he' : HasSum (fun k => PowerSeries.coeff k
      (quadratic T D * kernelSeries 1 T D))
      ((1 - T + D) * ∑' k, kernelCoeff 1 T D k) := by
    simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      kernelCoeff] using he
  have hprod : quadratic T D * kernelSeries 1 T D = 1 := by
    simp only [kernelSeries, pow_one]
    exact PowerSeries.mul_inv_cancel _ (by simp)
  rw [hprod] at he'
  have h1 : HasSum (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ)) 1 := by
    simpa only [← Polynomial.coe_one, Polynomial.coeff_coe, Polynomial.eval_one]
      using hasSum_poly (1 : Polynomial ℂ)
  have hne : 1 - T + D ≠ 0 := by
    intro hz
    have h := he'.unique h1
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hd : (1 - A.conjTranspose * B).det = 1 - T + D := by
    have h := Matrix.eval_charpoly (A.conjTranspose * B) 1
    rw [Matrix.charpoly_fin_two] at h
    simpa [T, D] using h.symm
  rwa [hd]
