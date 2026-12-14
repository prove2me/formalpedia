-- Prove2me | solution 1 for OnDemandRideHailing.CallNoCall.proof_theorem_4_rate_domination
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:00.301252+00:00
-- url     : https://prove2.me/submissions/cdb1b31d-d40e-4422-ac57-1bd87c85a211

import Mathlib
import Definitions.hex_cb.hex_24.Def_OnDemandRideHailing_CallNoCall_muCall1
import Definitions.hex_b4.hex_a0.Def_OnDemandRideHailing_CallNoCall_muNoCall

open OnDemandRideHailing.CallNoCall

private lemma power_time {v R : ℝ} (hv : 0 < v) (hR : 0 < R) (p : ℕ) :
    (∫ t in (0 : ℝ)..R / v, ((R - v * t) / R) ^ p) = R / (v * (p + 1)) := by
  have hT := (div_pos hR hv).ne'
  have affine (t : ℝ) : (R - v * t) / R = 1 - t / (R / v) := by
    field_simp
  simp_rw [affine]
  rw [intervalIntegral.integral_comp_sub_div (fun x : ℝ => x ^ p) hT 1,
    integral_pow, smul_eq_mul, div_self hT, zero_div, sub_zero, sub_self,
    one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero, mul_one_div, div_div]

-- Dropping a nonpositive quadratic exponent gives a lower bound for the rate.
private lemma rate_bound {d v R N a b : ℝ} (hd : 0 < d) (hv : 0 < v) (hR : 0 < R)
    (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 < b) (p : ℕ) :
    let base := N / (d / v + R / (v * (p + 1)))
    let weighted := N / (d / v + ∫ t in (0 : ℝ)..R / v,
      ((R - v * t) / R) ^ p * Real.exp (-(a * t ^ 2 / b)))
    base ≤ weighted ∧ (0 < a → base < weighted) := by
  let f (t : ℝ) := ((R - v * t) / R) ^ p
  let g (t : ℝ) := f t * Real.exp (-(a * t ^ 2 / b))
  have hT := div_pos hR hv
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hf (t : ℝ) (ht : t ≤ R / v) : 0 ≤ f t := by
    have hvt : v * t ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hv).mp ht
    exact pow_nonneg (div_nonneg (sub_nonneg.mpr hvt) hR.le) _
  have hgf (t : ℝ) (ht : t ≤ R / v) : g t ≤ f t := by
    apply mul_le_of_le_one_right (hf t ht)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hden : 0 < d / v + ∫ t in (0 : ℝ)..R / v, g t := by
    refine add_pos_of_pos_of_nonneg (div_pos hd hv) (intervalIntegral.integral_nonneg hT.le ?_)
    exact fun t ht => mul_nonneg (hf t ht.2) (Real.exp_pos _).le
  dsimp only
  rw [← power_time hv hR p]
  constructor
  · apply div_le_div_of_nonneg_left hN.le hden
    exact add_le_add le_rfl (intervalIntegral.integral_mono_on hT.le
      (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _) (fun t ht => hgf t ht.2))
  · intro ha'
    apply div_lt_div_of_pos_left hN hden
    refine add_lt_add_of_le_of_lt le_rfl ?_
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
      cg.continuousOn cf.continuousOn (fun t ht => hgf t ht.2) ?_
    obtain ⟨t, ht, ht'⟩ := exists_between hT
    have hvt : v * t < R := by rw [mul_comm]; exact (lt_div_iff₀ hv).mp ht'
    refine ⟨t, ⟨ht.le, ht'.le⟩, mul_lt_of_lt_one_right
      (pow_pos (div_pos (sub_pos.mpr hvt) hR) p) ?_⟩
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

theorem solution {lam d v R : ℝ} {k : ℕ}
    (hlam : 0 ≤ lam) (hd : 0 < d) (hv : 0 < v) (hR : 0 < R) (hk : 1 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → muCall1 d v k R n ≤ muNoCall lam d v k R n) ∧
      (∀ n : ℕ, 1 ≤ n → ¬ (lam = 0 ∧ k < n) → ¬ (n = 1 ∧ k = 1) →
        muCall1 d v k R n < muNoCall lam d v k R n) := by
  suffices both : ∀ n : ℕ, 1 ≤ n →
      muCall1 d v k R n ≤ muNoCall lam d v k R n ∧
      (¬ (lam = 0 ∧ k < n) → ¬ (n = 1 ∧ k = 1) →
        muCall1 d v k R n < muNoCall lam d v k R n) from
    ⟨fun n hn => (both n hn).1, fun n hn => (both n hn).2⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have ha := mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg v)
  have hb : 0 < 2 * R * d := by positivity
  unfold muCall1 muNoCall
  rcases lt_trichotomy n k with h | h | h
  · rw [if_pos h, if_pos h.le]
    have hle := (rate_bound hd hv hR hn0 ha hb (k - n + 1)).1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h.le] at hle
    have hdiff : (0 : ℝ) < (k : ℝ) - n := sub_pos.mpr (by exact_mod_cast h)
    have ht := div_lt_div_of_pos_left hR (show 0 < v * ((k : ℝ) - n + 1) by positivity)
      (mul_lt_mul_of_pos_left (lt_add_one _) hv)
    have hrate := lt_of_lt_of_le
      (div_lt_div_of_pos_left hn0 (add_pos (div_pos hd hv)
        (div_pos hR (mul_pos hv (by positivity)))) (add_lt_add_of_le_of_lt le_rfl ht)) hle
    exact ⟨hrate.le, fun _ _ => hrate⟩
  · subst k
    rw [if_neg (lt_irrefl n), if_pos rfl, if_pos le_rfl, Nat.sub_self, zero_add]
    obtain ⟨hle, hlt⟩ := rate_bound hd hv hR hn0 ha hb 1
    rw [Nat.cast_one, one_add_one_eq_two, mul_comm v 2] at hle hlt
    refine ⟨hle, fun _ hne => hlt ?_⟩
    have hn2 : 1 < n := lt_of_le_of_ne hn (fun e => hne ⟨e.symm, e.symm⟩)
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hn2)) (pow_pos hv 2)
  · rw [if_neg h.not_gt, if_neg h.ne', if_neg h.not_ge]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
    obtain ⟨hle, hlt⟩ := rate_bound hd hv hR hk0 (mul_nonneg hlam hv.le)
      (show 0 < 2 * R by positivity) (n - k)
    rw [Nat.cast_sub h.le] at hle hlt
    exact ⟨hle, fun hne _ => hlt (mul_pos (lt_of_le_of_ne hlam
      (fun e => hne ⟨e.symm, h⟩)) hv)⟩
