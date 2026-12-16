-- Prove2me | solution 1 for SpectralNorm.specNorm_le_frobNorm
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:18:44.749042+00:00
-- url     : https://prove2.me/submissions/0cc6c7ac-a3d2-407f-b2da-8131719c1c9d

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms

open scoped Matrix ComplexConjugate

noncomputable section

namespace LIBX
theorem frobNorm_eq_sqrt {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem frobNorm_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := by rw [frobNorm_eq_sqrt]; positivity

open scoped Matrix.Norms.L2Operator in
theorem spec_le_frob {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A ≤ frobNorm A := by
  rw [show specNorm A = ‖A‖ from rfl, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) ?_
  intro v
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v
      = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl
  rw [hap, EuclideanSpace.norm_eq]
  have hrow : ∀ i : m, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2
      ≤ (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    intro i
    set row : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => conj (A i j)) with hrowdef
    have hinner : inner ℂ row v = (A *ᵥ WithLp.ofLp v) i := by
      rw [PiLp.inner_apply, Matrix.mulVec]
      simp only [hrowdef, dotProduct, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    have hcs : ‖inner ℂ row v‖ ≤ ‖row‖ * ‖v‖ := norm_inner_le_norm (𝕜 := ℂ) row v
    rw [hinner] at hcs
    have hrn : ‖row‖ ^ 2 = ∑ j, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [hrowdef]
    calc ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2 ≤ (‖row‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, hrn]
  have hsum : (∑ i, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2)
      ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hrow i)
  rw [frobNorm_eq_sqrt]
  rw [show Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖
      = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt hsum
end LIBX

theorem solution {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A ≤ frobNorm A :=
  LIBX.spec_le_frob A

end
