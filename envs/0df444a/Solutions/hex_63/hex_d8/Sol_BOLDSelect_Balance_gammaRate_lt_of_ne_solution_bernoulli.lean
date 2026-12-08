-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_lt_of_ne_solution_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:29:12.729591+00:00
-- url     : https://prove2.me/submissions/2cef746f-45a7-4784-8835-875d092f9423

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bv_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bv_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part v t hv.1 ht.1
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part_lt v t hv.1 ht.1 hne
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma bv_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x ∧ θ x < 1)
    (hθy : 0 < θ y ∧ θ y < 1) (hx : 0 < N x) (hy : 0 < N y)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ root Fam N θ x y) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by
  have hv01 : 0 < v ∧ v < 1 := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [uIcc_of_le h] at hv; exact ⟨by linarith [hv.1, hθx.1], by linarith [hv.2, hθy.2]⟩
    · rw [uIcc_of_ge h] at hv; exact ⟨by linarith [hv.1, hθy.1], by linarith [hv.2, hθx.2]⟩
  have hg := gammaRate_bernoulli Fam hFam N θ x y hx hy hθx hθy
  have hr := root_bernoulli Fam hFam N θ x y hx hy hθx hθy
  set A : ℝ := (N x : ℝ) with hA
  set B : ℝ := (N y : ℝ) with hB
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast hx
  have hB0 : 0 < B := by rw [hB]; exact_mod_cast hy
  set W : ℝ := (A * (Real.log (θ x) - Real.log (1 - θ x)) +
    B * (Real.log (θ y) - Real.log (1 - θ y))) / (A + B) with hW
  set U : ℝ := 1 / (1 + Real.exp (-W)) with hU
  dsimp only at hg
  rw [hr] at hvu
  obtain ⟨hU01, hlogit⟩ := bv_logit W U (by rw [hU, one_div])
  have key : (A + B) * W = A * (Real.log (θ x) - Real.log (1 - θ x)) +
      B * (Real.log (θ y) - Real.log (1 - θ y)) := by
    rw [hW]; field_simp
  have hU1 : 0 < 1 - U := by linarith [hU01.2]
  have hv1 : 0 < 1 - v := by linarith [hv01.2]
  have hx1 : 0 < 1 - θ x := by linarith [hθx.2]
  have hy1 : 0 < 1 - θ y := by linarith [hθy.2]
  rw [Real.log_div hU01.1.ne' hU1.ne'] at hlogit
  have hK := bv_K_pos v U hv01 hU01 hvu
  have kx := bv_K_nonneg U (θ x) hU01 hθx
  have ky := bv_K_nonneg U (θ y) hU01 hθy
  have vx := bv_K_nonneg v (θ x) hv01 hθx
  have vy := bv_K_nonneg v (θ y) hv01 hθy
  rw [hg, bv_rate Fam hFam x v (θ x) hv01 hθx, bv_rate Fam hFam y v (θ y) hv01 hθy]
  have c1 : (N x : ℝ≥0∞) = ENNReal.ofReal A := by rw [hA, ENNReal.ofReal_natCast]
  have c2 : (N y : ℝ≥0∞) = ENNReal.ofReal B := by rw [hB, ENNReal.ofReal_natCast]
  rw [c1, c2, ← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul hB0.le,
    ← ENNReal.ofReal_add (mul_nonneg hA0.le vx) (mul_nonneg hB0.le vy)]
  rw [Real.log_div hv01.1.ne' hU01.1.ne', Real.log_div hv1.ne' hU1.ne'] at hK
  rw [Real.log_div hU01.1.ne' hθx.1.ne', Real.log_div hU1.ne' hx1.ne'] at kx ⊢
  rw [Real.log_div hU01.1.ne' hθy.1.ne', Real.log_div hU1.ne' hy1.ne'] at ky ⊢
  rw [Real.log_div hv01.1.ne' hθx.1.ne', Real.log_div hv1.ne' hx1.ne'] at vx ⊢
  rw [Real.log_div hv01.1.ne' hθy.1.ne', Real.log_div hv1.ne' hy1.ne'] at vy ⊢
  have e : (A * (v * (Real.log v - Real.log (θ x)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ x))) +
      B * (v * (Real.log v - Real.log (θ y)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ y)))) -
      (A * (U * (Real.log U - Real.log (θ x)) + (1 - U) * (Real.log (1 - U) - Real.log (1 - θ x))) +
      B * (U * (Real.log U - Real.log (θ y)) + (1 - U) * (Real.log (1 - U) - Real.log (1 - θ y)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * (A + B) * hlogit + (v - U) * key
  have hpos : 0 < A * (v * (Real.log v - Real.log (θ x)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ x))) +
      B * (v * (Real.log v - Real.log (θ y)) + (1 - v) * (Real.log (1 - v) - Real.log (1 - θ y))) := by
    nlinarith [mul_pos (add_pos hA0 hB0) hK, mul_nonneg hA0.le kx, mul_nonneg hB0.le ky]
  rw [ENNReal.ofReal_lt_ofReal_iff hpos]
  nlinarith [mul_pos (add_pos hA0 hB0) hK]


