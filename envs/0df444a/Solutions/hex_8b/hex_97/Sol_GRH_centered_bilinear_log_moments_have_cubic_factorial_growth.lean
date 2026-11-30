-- Prove2me | solution 1 for GRH.centered_bilinear_log_moments_have_cubic_factorial_growth
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T10:12:41.627537+00:00
-- url     : https://prove2.me/submissions/742c8498-31f5-413d-abb4-7ee13ee76cae

import Theorems.hex_7f.hex_5f.Thm_GRH_stretched_exponential_centered_bilinear_and_rational_major_arc_bounds
import Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.LogMoments GRH.ExponentialMoebius

private theorem sc1 (n : ℕ) : 1≤scale n := by unfold scale;linarith [Real.log_nonneg (by simp : (1:ℝ)≤(n:ℝ)+1)]
private theorem cube (n : ℕ) : rootLog n ^ 3 = scale n := by
  unfold rootLog
  rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans (sc1 n))]
  norm_num

theorem solution : ∃ r : ℝ, 0<r ∧ ∀ (q : ℕ) [NeZero q], ∃ C : ℝ, 0≤C ∧
    ∀ a : ZMod q, (∀ k : ℕ, 0≤ moment q a k ∧ moment q a k ≤ C*((3*k).factorial:ℝ)/r^k) ∧
      ∀ t : ℝ, 0<t → t<r → Summable (fun k : ℕ => moment q a k*t^k/((3*k).factorial:ℝ)) := by
  obtain ⟨c,cp,est⟩ := GRH.stretched_exponential_centered_bilinear_and_rational_major_arc_bounds.2
  let r := c^3
  have rp : 0<r := pow_pos cp _
  refine ⟨r,rp,?_⟩
  intro q _
  obtain ⟨C,hC,hs⟩ := est q
  refine ⟨C,hC,?_⟩
  intro a
  have pos (k n : ℕ) : 0≤coefficient q a k n := by
    unfold coefficient
    exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (Real.log_nonneg (by simp)) k)
  have bounded := GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums.2.2 q a
  have m0 (k : ℕ) : 0≤ moment q a k := (pos k 0).trans (le_ciSup (bounded k) 0)
  have mk (k : ℕ) : moment q a k ≤ C*((3*k).factorial:ℝ)/r^k := by
    apply ciSup_le
    intro n
    let u := rootLog n
    let b := |GRH.centeredMoebiusBilinear q a n| / ((n:ℝ)+1)
    have bp : 0≤b := div_nonneg (abs_nonneg _) (by positivity)
    have up : 0≤u := Real.rpow_nonneg (zero_le_one.trans (sc1 n)) _
    have cn : b*Real.exp (c*u)≤C := by
      dsimp only [b];rw [div_mul_eq_mul_div];apply (div_le_iff₀ (by positivity)).mpr
      exact (hs a n).trans (by linarith)
    have fp : (0:ℝ)<(3*k).factorial := by exact_mod_cast Nat.factorial_pos _
    have ee := (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp (c*u) (mul_nonneg cp.le up) (3*k))
    have l0 := Real.log_nonneg (by simp : (1:ℝ)≤(n:ℝ)+1)
    have l := pow_le_pow_left₀ l0 (show Real.log ((n:ℝ)+1)≤u^3 by dsimp only [u];rw [cube];unfold scale;linarith) k
    rw [←pow_mul] at l
    have rr : r^k=c^(3*k) := (pow_mul c 3 k).symm
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    change b*Real.log ((n:ℝ)+1)^k*r^k ≤ _
    rw [rr]
    rw [mul_pow] at ee
    nlinarith only [mul_le_mul_of_nonneg_left l (mul_nonneg bp (pow_nonneg cp.le (3*k))),
      mul_le_mul_of_nonneg_left ee bp,mul_le_mul_of_nonneg_right cn fp.le]
  refine ⟨fun k => ⟨m0 k,mk k⟩,?_⟩
  intro t tp tr
  have geo := (summable_geometric_of_lt_one (div_nonneg tp.le rp.le) ((div_lt_one rp).mpr tr)).mul_left C
  apply Summable.of_nonneg_of_le _ _ geo
  · intro k;exact div_nonneg (mul_nonneg (m0 k) (pow_nonneg tp.le _)) (Nat.cast_nonneg _)
  · intro k
    have f : (0:ℝ)<(3*k).factorial := by exact_mod_cast Nat.factorial_pos _
    calc
      _ ≤ (C*((3*k).factorial:ℝ)/r^k)*t^k/(3*k).factorial :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mk k) (pow_nonneg tp.le _)) f.le
      _ = C*(t^k/r^k) := by field_simp [f.ne',pow_ne_zero k rp.ne']
      _ = C*(t/r)^k := congrArg (C*·) (div_pow t r k).symm
