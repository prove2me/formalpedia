-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.enestrom_kakeya_scaled_annulus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:07:30.987155+00:00
-- url     : https://prove2.me/submissions/e653828b-ea49-4282-851b-e15df560a1c0

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_83.hex_da.Thm_EigenvalueLocalizationRootGeometry_pos_pow_int

open EigenvalueLocalizationRootGeometry

theorem solution (a : Nat → Int) (p q : Int) (d : Nat)
    (hp : 0 < p) (hq : 0 < q) (hratio : ∀ k, k < d → q * a k ≤ p * a (k + 1)) :
    (∀ k, k < d → a k * p ^ k * q ^ (d - k) ≤ a (k + 1) * p ^ (k + 1) * q ^ (d - (k + 1))) ∧
    (0 < a 0 → 0 < a 0 * p ^ 0 * q ^ d) := by
  constructor
  · intro k hk
    have h1 := hratio k hk
    have hpk : 0 < p ^ k := pos_pow_int p hp k
    have hqk : 0 < q ^ (d - (k + 1)) := pos_pow_int q hq (d - (k + 1))
    have hfac : 0 < p ^ k * q ^ (d - (k + 1)) := Int.mul_pos hpk hqk
    have hmul := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ p ^ k * q ^ (d - (k + 1)))
    have hpow_p : p ^ (k + 1) = p * p ^ k := by grind
    have hpow_q : q ^ (d - k) = q * q ^ (d - (k + 1)) := by
      have hsplit : d - k = (d - (k + 1)) + 1 := by omega
      rw [hsplit]; grind
    rw [hpow_p, hpow_q]
    grind
  · intro ha0
    have hqd : 0 < q ^ d := pos_pow_int q hq d
    have hp0 : p ^ 0 = 1 := by grind
    rw [hp0]
    have h1 : a 0 * 1 = a 0 := by grind
    rw [h1]
    exact Int.mul_pos ha0 hqd
