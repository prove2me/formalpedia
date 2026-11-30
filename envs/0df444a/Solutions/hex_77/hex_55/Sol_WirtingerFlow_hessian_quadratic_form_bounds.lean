-- Prove2me | solution 1 for WirtingerFlow.hessian_quadratic_form_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:17:53.772132+00:00
-- url     : https://prove2.me/submissions/977a1249-64e8-4bb6-8bbd-a87d2431cc70

import Mathlib
import Definitions.hex_b4.hex_cd.Def_WirtingerFlow_Basic

open MeasureTheory ProbabilityTheory Complex Matrix

namespace WirtingerFlow

theorem _root_.solution {R : Type*} [Fintype R] [Nonempty R] {n : ℕ}
    (a : R → Sig n) (x : Sig n) (hx : ‖x‖ = 1) (δ : ℝ)
    (hδ : opNorm (hess a (meas a x) x - expHess x) ≤ δ) (h : Sig n) (hh : ‖h‖ = 1) :
    (((1 / (Fintype.card R : ℝ) * ∑ r, ((inner ℂ h (a r) * inner ℂ (a r) x).re) ^ 2 : ℝ) : ℂ) =
      1 / 4 * (star (stack h) ⬝ᵥ (hess a (meas a x) x *ᵥ stack h))) ∧
    1 / (Fintype.card R : ℝ) * ∑ r, ((inner ℂ h (a r) * inner ℂ (a r) x).re) ^ 2 ≤
      (1 / 2 * ‖h‖ ^ 2 + 3 / 2 * (inner ℂ x h).re ^ 2 - 1 / 2 * (inner ℂ x h).im ^ 2) + δ / 2 ∧
    (1 / 2 * ‖h‖ ^ 2 + 3 / 2 * (inner ℂ x h).re ^ 2 - 1 / 2 * (inner ℂ x h).im ^ 2) - δ / 2 ≤
      1 / (Fintype.card R : ℝ) * ∑ r, ((inner ℂ h (a r) * inner ℂ (a r) x).re) ^ 2 := by
  classical
  let w : EuclideanSpace ℂ (Fin n ⊕ Fin n) := WithLp.toLp 2 (stack h)
  have hw : ‖w‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [w, stack, Fintype.sum_sum_type, ← EuclideanSpace.norm_sq_eq, hh]
  have bound (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
      ‖star (stack h) ⬝ᵥ (D *ᵥ stack h)‖ ≤ 2 * opNorm D := by
    rw [dotProduct_comm]
    change ‖inner ℂ w ((Matrix.toEuclideanCLM (𝕜 := ℂ) D) w)‖ ≤ _
    calc
      _ ≤ ‖w‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) D) w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (opNorm D * ‖w‖) := mul_le_mul_of_nonneg_left
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) D).le_opNorm w) (norm_nonneg _)
      _ = _ := by rw [show ‖w‖ * (opNorm D * ‖w‖) = ‖w‖^2 * opNorm D by ring, hw]
  let Q := fun D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ =>
    star (stack h) ⬝ᵥ (D *ᵥ stack h)
  have pairing (v : Sig n) : star (stack h) ⬝ᵥ stack v = ((2 * (inner ℂ h v).re : ℝ) : ℂ) := by
    simp only [stack, Function.star_sumElim, star_star, sumElim_dotProduct_sumElim]
    rw [dotProduct_comm (star _), dotProduct_star (WithLp.ofLp h), ← EuclideanSpace.inner_eq_star_dotProduct]
    exact Complex.add_conj _
  have rank (v : Fin n ⊕ Fin n → ℂ) :
      Q (vecMulVec v (star v)) = (star (stack h) ⬝ᵥ v) * star (star (stack h) ⬝ᵥ v) := by
    simp only [Q, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    rw [star_dotProduct (v := v) (w := stack h)]
    ring
  let b := fun r => inner ℂ (a r) x • a r
  have factor : hess a (meas a x) x = ((1 / (Fintype.card R : ℝ) : ℝ) : ℂ) •
      ∑ r, vecMulVec (stack (b r)) (star (stack (b r))) := by
    unfold hess
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have hk : (↑‖inner ℂ (a r) x‖ : ℂ)^2 = inner ℂ (a r) x * inner ℂ x (a r) := by
      rw [← Complex.mul_conj', inner_conj_symm]
    ext i j
    cases i <;> cases j <;>
      simp [b, meas, stack, vecMulVec_apply, ← Complex.mul_conj', star_def, pow_two] <;> ring_nf <;> rw [hk] <;> ring
  let S : ℝ := 1 / (Fintype.card R : ℝ) * ∑ r, ((inner ℂ h (a r) * inner ℂ (a r) x).re)^2
  have empirical : Q (hess a (meas a x) x) = 4 * (S : ℂ) := by
    rw [factor]
    simp only [Q, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    change _ * ∑ r, Q (vecMulVec (stack (b r)) (star (stack (b r)))) = _
    simp only [rank, pairing, b, inner_smul_right, star_def, Complex.conj_ofReal]
    simp only [S, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_left_comm (4 : ℂ), Finset.mul_sum (a := (4 : ℂ))]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm (inner ℂ (a r) x) (inner ℂ h (a r))]
    ring
  let c := inner ℂ x h
  let E : ℝ := 1 / 2 * ‖h‖^2 + 3 / 2 * c.re^2 - 1 / 2 * c.im^2
  let v := Sum.elim (WithLp.ofLp x) (-star (WithLp.ofLp x))
  have pv : star (stack h) ⬝ᵥ v = star c - c := by
    simp only [stack, v, Function.star_sumElim, star_star, sumElim_dotProduct_sumElim, dotProduct_neg]
    rw [star_dotProduct]
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, sub_eq_add_neg]
  have identity : Q 1 = 2 := by
    simp [Q, pairing, inner_self_eq_norm_sq_to_K, hh]
  have pop : Q (expHess x) = 4 * (E : ℂ) := by
    unfold expHess
    simp only [Q, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    change Q 1 + _ * Q (vecMulVec (stack x) (star (stack x))) - _ * Q (vecMulVec v (star v)) = _
    have hre : (inner ℂ h x).re = c.re := by
      change (inner ℂ h x).re = (inner ℂ x h).re
      rw [← inner_conj_symm h x, Complex.conj_re]
    rw [identity, rank, rank, pairing, pv, hre]
    unfold E
    generalize c = t
    apply Complex.ext
    all_goals norm_num [hh, star_def, Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  change (S : ℂ) = 1/4 * Q _ ∧ S ≤ E + δ/2 ∧ E - δ/2 ≤ S
  constructor
  · rw [empirical]; ring
  · have hb := (bound _).trans (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2))
    change ‖Q (hess a (meas a x) x - expHess x)‖ ≤ _ at hb
    have subQ : Q (hess a (meas a x) x - expHess x) = Q (hess a (meas a x) x) - Q (expHess x) := by
      simp [Q, sub_mulVec, dotProduct_sub]
    rw [subQ, empirical, pop, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
    norm_num at hb
    constructor <;> linarith [le_abs_self (S-E), neg_le_abs (S-E)]

end WirtingerFlow
