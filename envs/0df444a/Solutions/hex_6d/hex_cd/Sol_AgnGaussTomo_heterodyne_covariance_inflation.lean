-- Prove2me | solution 1 for AgnGaussTomo.heterodyne_covariance_inflation
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T20:57:43.216658+00:00
-- url     : https://prove2.me/submissions/a59aa427-dfdb-4447-a7dd-63a6c3221824

import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

namespace AgnGaussTomo

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma operator_le_frob {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : ‖B‖ ≤ frobNorm B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  change ‖Matrix.toEuclideanLin B x‖ ≤ frobNorm B * ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, frobNorm,
      ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) x.ofLp

/-- The inflated heterodyne estimator of Appendix A.2.1, equation (93).
The assumptions are the symmetric covariance estimate and the whitened Frobenius
error in Proposition 2.9. The bound is valid also for zero-dimensional matrices. -/
theorem heterodyne_covariance_inflation {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U : Matrix ι ι ℝ) (ζ : ℝ) (hζlt : ζ < 1)
    (hsymm : U.transpose = U)
    (hCov : ((1 / 2 : ℝ) • (V + 1)).PosDef)
    (herr : frobNorm ((CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ * U *
      (CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ - 1) ≤ ζ) :
    let Vhat := (2 / (1 - ζ)) • U - 1
    (Vhat - V).PosSemidef ∧
      ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · intro Vhat
    have trivial (M : Matrix ι ι ℝ) : M.PosSemidef := by
      rw [Subsingleton.elim M 0]
      exact Matrix.PosSemidef.zero
    exact ⟨trivial _, trivial _⟩
  let Cov := (1 / 2 : ℝ) • (V + 1)
  let R := CFC.sqrt Cov
  let X := R⁻¹ * U * R⁻¹ - 1
  change frobNorm X ≤ ζ at herr
  have hR : Rᴴ = R := (CFC.sqrt_nonneg Cov).posSemidef.isHermitian
  have hi : (R⁻¹)ᴴ = R⁻¹ := (CFC.sqrt_nonneg Cov).posSemidef.inv.isHermitian
  have rr : R * R = Cov := CFC.sqrt_mul_sqrt_self _ hCov.posSemidef.nonneg
  have hu : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp
    rw [sq, rr]
    exact hCov.isUnit
  have hr := R.isUnit_iff_isUnit_det.mp hu
  have hX : IsSelfAdjoint X := by
    change (R⁻¹ * U * R⁻¹ - 1)ᴴ = _
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hi,
      show Uᴴ = U from (conjTranspose_eq_transpose_of_trivial U).trans hsymm, mul_assoc, X]
  have hn := (operator_le_frob X).trans herr
  have hb (t : ℝ) (ht : t ∈ spectrum ℝ X) : |t| ≤ ζ := by
    simpa only [← Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem ht).trans hn
  have lo : 0 ≤ cfc (fun t : ℝ => ζ + t) X :=
    cfc_nonneg (fun t ht => by linarith [(abs_le.mp (hb t ht)).1])
  have up : 0 ≤ cfc (fun t : ℝ => ζ - t) X :=
    cfc_nonneg (fun t ht => sub_nonneg.mpr (abs_le.mp (hb t ht)).2)
  rw [cfc_add .., cfc_const ζ X hX, cfc_id' ℝ X hX, Algebra.algebraMap_eq_smul_one] at lo
  rw [cfc_sub .., cfc_const ζ X hX, cfc_id' ℝ X hX, Algebra.algebraMap_eq_smul_one] at up
  have hx : R * X * R = U - Cov := by
    simp [X, mul_sub, sub_mul, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hr,
      Matrix.nonsing_inv_mul _ hr, rr]
  have hlo := lo.posSemidef.conjTranspose_mul_mul_same R
  have hup := up.posSemidef.conjTranspose_mul_mul_same R
  rw [hR, mul_add, add_mul, hx, Matrix.mul_smul, mul_one, Matrix.smul_mul, rr] at hlo
  rw [hR, mul_sub, sub_mul, hx, Matrix.mul_smul, mul_one, Matrix.smul_mul, rr] at hup
  have hp : 0 ≤ 2 / (1 - ζ) := by positivity
  let Vhat := (2 / (1 - ζ)) • U - 1
  have el : Vhat - V = (2 / (1 - ζ)) • (ζ • Cov + (U - Cov)) := by
    ext i j
    simp only [Vhat, Cov, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [ne_of_gt (sub_pos.mpr hζlt)]
    ring
  have eu : (2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V) =
      (2 / (1 - ζ)) • (ζ • Cov - (U - Cov)) := by
    ext i j
    simp only [Vhat, Cov, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [ne_of_gt (sub_pos.mpr hζlt)]
    ring
  exact ⟨el ▸ hlo.smul hp, eu ▸ hup.smul hp⟩

end AgnGaussTomo

open AgnGaussTomo
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (V U : Matrix ι ι ℝ) (ζ : ℝ) (hζlt : ζ < 1)
    (hsymm : U.transpose = U)
    (hCov : ((1 / 2 : ℝ) • (V + 1)).PosDef)
    (herr : frobNorm ((CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ * U *
      (CFC.sqrt ((1 / 2 : ℝ) • (V + 1)))⁻¹ - 1) ≤ ζ) :
    let Vhat := (2 / (1 - ζ)) • U - 1
    (Vhat - V).PosSemidef ∧
      ((2 * ζ / (1 - ζ)) • (V + 1) - (Vhat - V)).PosSemidef := AgnGaussTomo.heterodyne_covariance_inflation V U ζ hζlt hsymm hCov herr
