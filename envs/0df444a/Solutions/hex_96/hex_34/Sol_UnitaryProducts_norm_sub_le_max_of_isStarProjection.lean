-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_max_of_isStarProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:13:15.121151+00:00
-- url     : https://prove2.me/submissions/d5c12ae7-e572-498f-b5e9-c83616690a85

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_27.hex_45.Thm_UnitaryProducts_norm_le_of_apply_le
public import Theorems.hex_77.hex_25.Thm_UnitaryProducts_inner_starProjection_complement_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {P Q : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖P - Q‖ ≤ max ‖(1 - Q) * P‖ ‖(1 - P) * Q‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let C := max ‖(1 - Q) * P‖ ‖(1 - P) * Q‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have hstar : ‖Q * (1 - P)‖ = ‖(1 - P) * Q‖ := by
    rw [← norm_star (Q * (1 - P)), Matrix.star_mul, hP.one_sub.isSelfAdjoint.star_eq,
      hQ.isSelfAdjoint.star_eq]
  apply norm_le_of_apply_le hC
  intro x
  have hPP : T P (T P x) = T P x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, hP.isIdempotentElem.eq]
  have hPcPc : T (1 - P) (T (1 - P) x) = T (1 - P) x := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, hP.one_sub.isIdempotentElem.eq]
  -- Split `(P - Q)x = (1 - Q)(Px) - Q((1 - P)x)`; each part is bounded by `C` times its input.
  have hdec : T (P - Q) x = T (1 - Q) (T P x) - T Q (T (1 - P) x) := by
    rw [show P - Q = (1 - Q) * P - Q * (1 - P) by noncomm_ring, map_sub,
      ContinuousLinearMap.sub_apply, map_mul, map_mul, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
  have hleft : ‖T (1 - Q) (T P x)‖ ≤ C * ‖T P x‖ := by
    calc ‖T (1 - Q) (T P x)‖ = ‖T ((1 - Q) * P) (T P x)‖ := by
            rw [map_mul, ContinuousLinearMap.mul_apply, hPP]
      _ ≤ ‖T ((1 - Q) * P)‖ * ‖T P x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(1 - Q) * P‖ * ‖T P x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ C * ‖T P x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hright : ‖T Q (T (1 - P) x)‖ ≤ C * ‖T (1 - P) x‖ := by
    calc ‖T Q (T (1 - P) x)‖ = ‖T (Q * (1 - P)) (T (1 - P) x)‖ := by
            rw [map_mul, ContinuousLinearMap.mul_apply, hPcPc]
      _ ≤ ‖T (Q * (1 - P))‖ * ‖T (1 - P) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖Q * (1 - P)‖ * ‖T (1 - P) x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ C * ‖T (1 - P) x‖ := by
          rw [hstar]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  -- The two parts are orthogonal, and so are `Px` and `(1 - P)x`: Pythagoras on both sides.
  have horth : inner ℂ (T (1 - Q) (T P x)) (-T Q (T (1 - P) x)) = 0 := by
    rw [inner_neg_right, neg_eq_zero, inner_eq_zero_symm]
    exact inner_starProjection_complement_eq_zero hQ _ _
  have hpyth : ‖T (1 - Q) (T P x) - T Q (T (1 - P) x)‖ ^ 2 =
      ‖T (1 - Q) (T P x)‖ ^ 2 + ‖T Q (T (1 - P) x)‖ ^ 2 := by
    rw [sub_eq_add_neg, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_neg, sq, sq]
  have hsplit : ‖x‖ ^ 2 = ‖T P x‖ ^ 2 + ‖T (1 - P) x‖ ^ 2 := by
    rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (inner_starProjection_complement_eq_zero hP x x), ← ContinuousLinearMap.add_apply,
      ← _root_.map_add, add_sub_cancel, map_one, ContinuousLinearMap.one_apply]
  change ‖T (P - Q) x‖ ≤ C * ‖x‖
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero,
    hdec, hpyth, mul_pow, hsplit, mul_add]
  exact add_le_add
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hleft 2)
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hright 2)
end UnitaryProducts
