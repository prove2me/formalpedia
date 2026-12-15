-- Prove2me | solution 1 for XYSort.potential
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:59.584903+00:00
-- url     : https://prove2.me/submissions/c5cba662-cbfe-447c-af89-ff4c7f1aa047

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace XYSort
open Finset

private lemma log_lower (a b d : ℝ) (ha : -(1/8) ≤ a) (hd : d ≤ 1/8)
    (h1 : 0 ≤ a - b) (h2 : a - b ≤ d) :
    a - 2*a^2 - 2*d ≤ Real.log (1+b) := by
  have hb : -(1/4) ≤ b := by linarith
  have hp : 0 < 1+b := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
  have h3 := mul_nonneg (sq_nonneg a) (show 0 ≤ 1 + 2*b by linarith)
  have h4 := mul_nonneg (show 0 ≤ a + 1/8 by linarith) h1
  have h5 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ b + 1/4 by linarith)
  linarith only [h1,h2,h3,h4,h5]

private lemma residual_lower {m : ℕ} (H : ℝ) (hH : 0 < H) (r u : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i - u i)
    (hu : (m : ℝ) / (2 * H) <
      ((univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    (m : ℝ) / (18*H) ≤ ∑ i, (r i)^2 := by
  let S := univ.filter (fun i => 1 / 3 < u i)
  calc
    _ = ((m : ℝ) / (2*H)) * (1/9) := by field_simp; ring
    _ ≤ (S.card : ℝ) * (1/9) := mul_le_mul_of_nonneg_right hu.le (by norm_num)
    _ = ∑ _i ∈ S, (1/9 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (r i)^2 := by
      apply sum_le_sum
      intro i hi
      have hi' : 1/3 < u i := (mem_filter.mp hi).2
      nlinarith [hr i, sq_nonneg (r i - 1/3)]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

theorem _root_.solution {m : ℕ} (hm : 0 < m) (H η : ℝ) (hH : 1 ≤ H)
    (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (r u : Fin m → ℝ)
    (h6 : ∑ i, (r i)^2 ≤ (m : ℝ))
    (h7 : ∑ i, (r i)^2 ≤ ∑ i, r i)
    (hround : ∀ i, 0 ≤ r i - u i ∧ r i - u i ≤ 1 / (1000 * H))
    (hupdate : (m : ℝ) / (2 * H) <
      ((Finset.univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    η * m / (32 * H) ≤ ∑ i, Real.log (1 + η * u i) := by
  have hH' : 0 < H := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hη' : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hm'), sq_nonneg (η - 1/8)]
  have hd : η / (1000*H) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : ∀ i, η * r i - 2*η^2 * (r i)^2 - 2*(η/(1000*H)) ≤
      Real.log (1 + η * u i) := by
    intro i
    have hi : (r i)^2 ≤ (m : ℝ) := le_trans
      (single_le_sum (f := fun j => (r j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h6
    have ha : -(1/8) ≤ η * r i := by
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg η), sq_nonneg (η * r i + 1/8)]
    rw [show 2*η^2*(r i)^2 = 2*(η*r i)^2 by ring]
    apply log_lower _ _ _ ha hd
    · rw [← mul_sub]
      exact mul_nonneg hη.le (hround i).1
    · rw [← mul_sub, ← mul_one_div η]
      exact mul_le_mul_of_nonneg_left (hround i).2 hη.le
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hp i))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hlo := residual_lower H hH' r u (fun i => (hround i).1) hupdate
  have hk : 0 ≤ η - 2*η^2 := by nlinarith [mul_le_mul_of_nonneg_left hη' hη.le]
  have hb : η * m / (32*H) ≤ (η - 2*η^2) * (m / (18*H)) - m * (2*(η/(1000*H))) := by
    field_simp
    nlinarith
  linarith only [hb, mul_le_mul_of_nonneg_left hlo hk, mul_le_mul_of_nonneg_left h7 hη.le]
end XYSort
