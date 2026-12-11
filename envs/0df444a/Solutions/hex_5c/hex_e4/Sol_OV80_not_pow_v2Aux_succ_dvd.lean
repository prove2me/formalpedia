-- Prove2me | solution 1 for OV80.not_pow_v2Aux_succ_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:18:51.186961+00:00
-- url     : https://prove2.me/submissions/9dff5b5e-3202-40b8-a64f-eed67e0c32dd

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (fuel n : Nat) (hn : n > 0) (hfuel : n ≤ fuel) :
    ¬ ((2 ^ (v2Aux fuel n + 1)) ∣ n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    simp only [v2Aux]
    have hne : (n == 0) = false := by
      cases n with
      | zero => omega
      | succ _ => rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    if he : n % 2 = 0 then
      have hbe : (n % 2 == 0) = true := by simp [he]
      rw [hbe]
      simp only [↓reduceIte]
      have hpos : n / 2 > 0 := by omega
      have hle : n / 2 ≤ fuel := by omega
      have hnd := ih (n / 2) hpos hle
      intro hdvd
      apply hnd
      have hpow : 2 ^ (1 + v2Aux fuel (n / 2) + 1) = 2 * 2 ^ (v2Aux fuel (n / 2) + 1) := by
        have hidx : 1 + v2Aux fuel (n / 2) + 1 = (v2Aux fuel (n / 2) + 1) + 1 := by omega
        rw [hidx, Nat.pow_succ']
      rw [hpow] at hdvd
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.mul_assoc] at hq
      omega
    else
      have hbe : (n % 2 == 0) = false := by simp [he]
      rw [hbe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      omega
