-- Prove2me | solution 1 for DistanceLaplacianCritical.rooks_coprime_T_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:07:11.291609+00:00
-- url     : https://prove2.me/submissions/f088655b-fa9e-40d8-8947-65c80fcc687e

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V
import Theorems.hex_b7.hex_6a.Thm_DistanceLaplacianCritical_coprime_a_two_a_sub_one
import Theorems.hex_cd.hex_3c.Thm_DistanceLaplacianCritical_rooks_transmission_factor_a

open DistanceLaplacianCritical

theorem solution (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.Coprime (b * (a - 1) + a * (b - 1)) (2 * a - 1) := by
  have hfac : (b * (a - 1) + a * (b - 1)) + a = b * (2 * a - 1) :=
    rooks_transmission_factor_a a b ha hb
  have hd_dvd : ∀ p, p ∣ (b * (a - 1) + a * (b - 1)) → p ∣ (2 * a - 1) → p ∣ a := by
    intro p hT h2a
    have hsum : p ∣ (b * (a - 1) + a * (b - 1)) + a := by
      rw [hfac]
      exact Nat.dvd_trans h2a (Nat.dvd_mul_left (2 * a - 1) b)
    exact (Nat.dvd_add_right hT).mp hsum
  have hg_dvd_T : Nat.gcd (b * (a - 1) + a * (b - 1)) (2 * a - 1) ∣ (b * (a - 1) + a * (b - 1)) :=
    Nat.gcd_dvd_left _ _
  have hg_dvd_2a : Nat.gcd (b * (a - 1) + a * (b - 1)) (2 * a - 1) ∣ (2 * a - 1) :=
    Nat.gcd_dvd_right _ _
  have hg_dvd_a : Nat.gcd (b * (a - 1) + a * (b - 1)) (2 * a - 1) ∣ a :=
    hd_dvd _ hg_dvd_T hg_dvd_2a
  have hg_dvd_one : Nat.gcd (b * (a - 1) + a * (b - 1)) (2 * a - 1) ∣ Nat.gcd a (2 * a - 1) :=
    Nat.dvd_gcd hg_dvd_a hg_dvd_2a
  rw [(coprime_a_two_a_sub_one a ha).gcd_eq_one] at hg_dvd_one
  exact Nat.eq_one_of_dvd_one hg_dvd_one
