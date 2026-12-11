-- Prove2me | solution 1 for CondExpCurvatureJump.carlen_maas_unassisted_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:32:48.23183+00:00
-- url     : https://prove2.me/submissions/2ee91c0d-17ca-40e5-90e1-68e571fdcb4f

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (num den : Int)
    (hden : 0 < den)
    (hlo : 10000 * den ≤ 23026 * num)
    (hhi : 23025 * num ≤ 10000 * den) :
    0 < cmA_scaled num den ∧
    25 * cmB_scaled num den + den * cmA_scaled num den < 0 := by
  unfold cmA_scaled cmB_scaled
  constructor
  · have hnum : 0 < num := by omega
    have h1 : 0 < 36091560 * den := by omega
    have h2 : 0 < 974472120 * num := by omega
    omega
  · -- Note Q(u) := 25*cmB_scaled + den*cmA_scaled
    -- = 1055655685 * den^2 - 5055075630 * num * den + 6024105675 * num^2
    -- Since the leading coefficient 6024105675 > 0, Q(u) is strictly convex in u!
    -- Therefore Q(u) ≤ max(Q(u_lo), Q(u_hi)) on [u_lo, u_hi] — prove via direct algebraic identity:
    -- For u in [a, b], (b - u)*(u - a) ≥ 0 => u^2 ≤ (a + b)*u - a*b!
    have hprod : 0 ≤ (10000 * den - 23025 * num) * (23026 * num - 10000 * den) :=
      Int.mul_nonneg (by omega) (by omega)
    -- Expand 530173650 * Q(u) + 6024105675 * (10000 - 23025*u) * (23026*u - 10000)
    -- = 94093006611100500 * u - 42729739840299750, which is strictly negative on [u_lo, u_hi].
    have hident :
        530173650 * (25 * (40782565 * den * den - 241181910 * num * den + 240964227 * num * num) +
                     den * (36091560 * den + 974472120 * num)) +
        6024105675 * ((10000 * den - 23025 * num) * (23026 * num - 10000 * den)) =
        den * (94093006611100500 * num - 42729739840299750 * den) := by
      grind
    have hlin : 94093006611100500 * num - 42729739840299750 * den < 0 := by
      have hscaled : 23025 * (94093006611100500 * num - 42729739840299750 * den) ≤
                     (94093006611100500 * 10000 - 42729739840299750 * 23025) * den := by
        have : 94093006611100500 * (23025 * num) ≤ 94093006611100500 * (10000 * den) :=
          Int.mul_le_mul_of_nonneg_left hhi (by omega)
        grind
      have hneg : (94093006611100500 * 10000 - 42729739840299750 * 23025 : Int) < 0 := by omega
      have hneg_den : (94093006611100500 * 10000 - 42729739840299750 * 23025) * den < 0 :=
        Int.mul_neg_of_neg_of_pos hneg hden
      omega
    have hrhs_neg : den * (94093006611100500 * num - 42729739840299750 * den) < 0 :=
      Int.mul_neg_of_pos_of_neg hden hlin
    have hterm_nonneg : 0 ≤ 6024105675 * ((10000 * den - 23025 * num) * (23026 * num - 10000 * den)) :=
      Int.mul_nonneg (by omega) hprod
    omega
