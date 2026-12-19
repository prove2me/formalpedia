-- Prove2me | solution 1 for BoundedRandDistortion.claim_A_1_least_lambda
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:06:17.610616+00:00
-- url     : https://prove2.me/submissions/655e58d3-3af2-415f-851b-5ce5035dd4ff

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

open BoundedRandDistortion

private theorem geometric_bound (k : ℕ) (hk : 7 ≤ k) :
    ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have h : (7 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (show 0 ≤ (2 / 3 : ℝ) ^ k by positivity)]

private theorem above_crossing (k : ℕ) (hk : 7 ≤ k) (θ z : ℝ)
    (hθ : 1 / 2 < θ) (hz : 2 / 3 ≤ z) (hz' : z ≤ 1) :
    1 - θ ≤ z * (1 - θ * z ^ k) := by
  have hz0 : 0 ≤ z := by linarith
  have hsq : 2 ≤ 1 + z + z ^ 2 := by nlinarith
  have h₃ : 2 * (1 - z) ≤ 1 - z ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hz')]
  have hp : z ^ (k+1) ≤ z ^ 3 := pow_le_pow_of_le_one hz0 hz' (by omega)
  have h : 2 * (1 - z) ≤ 1 - z ^ (k+1) := by linarith
  rw [pow_succ] at h
  nlinarith [mul_nonneg (show 0 ≤ θ - 1/2 by linarith) (show 0 ≤ 1 - z ^ k * z by linarith)]

set_option maxHeartbeats 800000 in
theorem solution (θ ε : ℝ) (k : ℕ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 7 ≤ k)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ)) :
    IsLeast {l : ℝ | IsFeasibleLambda θ k ε l} (lam θ k ε) := by
  have hpθ : 0 < θ := by linarith
  have hd : 0 < 1 - θ := by linarith
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hn : k ≠ 0 := by omega
  set c := 1 / ((k : ℝ) + 1) + ε with hcdef
  have hcp : 0 < c := by rw [hcdef]; positivity
  have hcθ : c ≤ θ := hc.trans ((div_le_iff₀ hk0).mpr (by nlinarith))
  let t := (c / θ) ^ (1 / (k : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ k = c / θ := by
    unfold t
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn]
  have ht1 : t ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn zero_le_one
    rw [he, one_pow, div_le_one hpθ]
    exact hcθ
  have ht2 : 2 / 3 ≤ t := by
    apply le_of_pow_le_pow_left₀ hn ht.le
    rw [he]
    calc
      _ ≤ 1 / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact geometric_bound k hk
      _ ≤ c := by linarith
      _ ≤ c / θ := by rw [le_div_iff₀ hpθ]; nlinarith
  have hcEq : c = θ * t ^ k := by rw [he, mul_div_cancel₀ _ hpθ.ne']
  have hlam : lam θ k ε = θ / (1 - θ) * t := by
    unfold lam t
    rw [hcdef, add_div, div_div, mul_comm ((k : ℝ) + 1) θ]
  rw [hlam]
  constructor
  · refine ⟨by positivity, ?_⟩
    intro p hp
    rcases le_total p t with hpt | htp
    · apply le_max_of_le_left
      convert hpt using 1
      field_simp
    · apply le_max_of_le_right
      have hp0 := hp.1
      have hz : 2 / 3 ≤ t / p :=
        ht2.trans ((le_div_iff₀ hp0).mpr (mul_le_of_le_one_right ht.le hp.2))
      have hz' : t / p ≤ 1 := (div_le_one hp0).mpr htp
      have hh := above_crossing k hk θ (t / p) hθ0 hz hz'
      have hrewrite : θ * (t / p) ^ k = c * (p ^ k)⁻¹ := by
        rw [div_pow, ← mul_div_assoc, ← hcEq, div_eq_mul_inv]
      rw [hrewrite] at hh
      calc
        p = p / (1 - θ) * (1 - θ) := (div_mul_cancel₀ _ hd.ne').symm
        _ ≤ p / (1 - θ) * (t / p * (1 - c * (p ^ k)⁻¹)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by rw [hcdef]; field_simp <;> ring
  · intro l hl
    have h := hl.2 t ⟨ht, ht1⟩
    change t ≤ max (l / θ * (1 - θ)) (l / θ * (1 - c * (t ^ k)⁻¹)) at h
    have ht' : c * (t ^ k)⁻¹ = θ := by
      rw [hcEq, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [ht', max_self] at h
    have hh := mul_le_mul_of_nonneg_left h (div_pos hpθ hd).le
    calc
      _ ≤ θ / (1 - θ) * (l / θ * (1 - θ)) := hh
      _ = l := by field_simp
