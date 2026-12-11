-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_uniform_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:01:53.862244+00:00
-- url     : https://prove2.me/submissions/a16e8537-640c-4bf1-8631-2196134f5d75

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_af.hex_8d.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_le_two_pow
import Theorems.hex_fb.hex_c7.Thm_Airr_8DCR4W_DerandSunflowerSharp_fact_le_fact_mul_pow

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (p m c1 : Nat)
    (hcm : c1 ≤ m) (hk : m - c1 ≥ 1) (hsum : c1 + 2 * (m - c1) ≤ p) :
    let k := m - c1
    let S := p - c1
    binom m c1 * binom (S - k - 1) (k - 1) * 4 ^ S * fact p ≤
      2 ^ k * (2 ^ (3 * p - m - c1) * fact m * p ^ (p - m)) := by
  intro k S
  have hb1 : binom m c1 ≤ 2 ^ m := binom_le_two_pow m c1
  have hb2 : binom (S - k - 1) (k - 1) ≤ 2 ^ (S - k - 1) := binom_le_two_pow (S - k - 1) (k - 1)
  have hb2' : binom (S - k - 1) (k - 1) ≤ 2 ^ (S - k) :=
    Nat.le_trans hb2 (Nat.pow_le_pow_right (by omega) (by omega))
  have hfact : fact p ≤ fact m * p ^ (p - m) := by
    have hpd : m + (p - m) = p := by omega
    have h := fact_le_fact_mul_pow m (p - m)
    rw [hpd] at h
    exact h
  have h4S : 4 ^ S = 2 ^ (2 * S) := by
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_mul]
  have hsplit : 2 ^ (2 * S) = 2 ^ k * 2 ^ (2 * S - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hprod1 : binom m c1 * binom (S - k - 1) (k - 1) ≤ 2 ^ m * 2 ^ (S - k) :=
    Nat.mul_le_mul hb1 hb2'
  have hprod2 : binom m c1 * binom (S - k - 1) (k - 1) * 4 ^ S ≤
      (2 ^ m * 2 ^ (S - k)) * (2 ^ k * 2 ^ (2 * S - k)) := by
    rw [h4S, hsplit]
    exact Nat.mul_le_mul_right _ hprod1
  have hexp : (2 ^ m * 2 ^ (S - k)) * (2 ^ k * 2 ^ (2 * S - k)) =
      2 ^ k * 2 ^ (3 * p - m - c1) := by
    rw [Nat.mul_left_comm (2 ^ m * 2 ^ (S - k)) (2 ^ k) (2 ^ (2 * S - k)),
        Nat.mul_comm (2 ^ k) _,
        ← Nat.pow_add, ← Nat.pow_add]
    have hsum_exp : m + (S - k) + (2 * S - k) = 3 * p - m - c1 := by omega
    rw [hsum_exp, Nat.mul_comm]
  rw [hexp] at hprod2
  have htot := Nat.mul_le_mul hprod2 hfact
  have hR : 2 ^ k * 2 ^ (3 * p - m - c1) * (fact m * p ^ (p - m)) =
      2 ^ k * (2 ^ (3 * p - m - c1) * fact m * p ^ (p - m)) := by
    rw [Nat.mul_assoc (2 ^ k), ← Nat.mul_assoc (2 ^ (3 * p - m - c1)) (fact m)]
  rw [hR] at htot
  exact htot
