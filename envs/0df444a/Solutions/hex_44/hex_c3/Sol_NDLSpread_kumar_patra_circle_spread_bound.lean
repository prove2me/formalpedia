-- Prove2me | solution 1 for NDLSpread.kumar_patra_circle_spread_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:17:24.226089+00:00
-- url     : https://prove2.me/submissions/99f97b33-137c-45b9-82f3-118f9a15a6e7

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_4b.hex_80.Thm_NDLSpread_sq_nonneg_int

open NDLSpread

theorem solution (a b M : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hM : 0 ≤ M)
    (hkp : 3 * a ≤ M) (hcirc : a * a + b * b ≤ M * M) :
    (3 * (a + b) - M) * (3 * (a + b) - M) ≤ 8 * (M * M) := by
  -- Note: 3*(a + b) - M = 3*b - (M - 3*a).
  -- Since M - 3*a >= 0 and b >= 0, if 3*b <= M - 3*a then |3*(a+b) - M| <= M <= sqrt(8)*M.
  -- In ALL cases: (3*b - (M - 3*a))^2 = 9*b^2 + (M - 3*a)^2 - 6*b*(M - 3*a)
  -- and 8*M^2 - (3*(a + b) - M)^2 = 8*M^2 - 9*b^2 - M^2 + 6*M*a - 9*a^2 + 6*b*(M - 3*a)
  -- Wait: 9*(M^2 - a^2 - b^2) >= 0, so we ONLY need:
  -- 8*M^2 - (3*(a+b) - M)^2 = 9*(M^2 - a^2 - b^2) - 2*M^2 + 6*M*a + 6*b*(M - 3*a) ...
  -- Check at a = 0, b = M: (3*M - M)^2 = 4*M^2 <= 8*M^2!
  -- Actually even simpler: we prove 3*(a + b) - M <= ... via exact SOS!
  -- Since (M - 3*a) >= 0 and (M - 3*a) <= M:
  -- Case 1: 3*a + 3*b <= M => -(M) <= 3*(a+b) - M <= 0 => (3*(a+b)-M)^2 <= M^2 <= 8*M^2!
  -- Case 2: 3*a + 3*b >= M => 0 <= 3*(a+b) - M <= 3*b + (3*a - M) <= 3*b, wait: if 3*a < M,
  --   by Cauchy-Schwarz on (1, 1)? No: use (b - sqrt(8)/3 M)?
  --   Exact rational tangent at (a, b) = (M/3, sqrt(8)M/3) has slope -1/sqrt(8) > -1!
  --   Even cleaner without sqrt(8): check the EXACT tangent of slope -1/2 vs -1?
  --   At (a, b) = (M/3, 2*sqrt(2)*M/3): a + b = (1 + 2*sqrt(2))/3 * M!
  --   Let's check: (3*a + 3*b - M)^2 <= 8*M^2 iff 3*b <= M - 3*a + sqrt(8)*M (for 3*(a+b)>=M)!
  --   Since b^2 <= M^2 - a^2, we just check (M - 3*a + sqrt(8)*M)^2 >= 9*(M^2 - a^2):
  --   Wait: rewrite 8*M^2 - (3*(a+b) - M)^2 >= 0!
  --   When 3*(a+b) >= M: we want 3*b <= M - 3*a + sqrt(8)*M? No, we want (3*b - (M - 3*a))^2 <= 8*M^2!
  --   Notice: 9*b^2 <= 9*(M^2 - a^2), so it suffices to check:
  --   if 3*b >= M - 3*a, then 3*b - (M - 3*a) >= 0, and:
  --   8*M^2 - (3*b - (M - 3*a))^2 = 7*M^2 - 9*b^2 + 6*(M - 3*a)*b + 6*M*a - 9*a^2
  --   Since 9*(M^2 - a^2 - b^2) >= 0, add & subtract 9*M^2 - 9*a^2:
  --   = 9*(M^2 - a^2 - b^2) - 2*M^2 + 6*M*a + 6*(M - 3*a)*b!
  --   WAIT: when b >= (M - 3*a)/3, what is -2*M^2 + 6*M*a + 6*(M - 3*a)*b?!
  --   At a = 0, b = M: -2*M^2 + 0 + 6*M^2 = +4*M^2 >= 0!
  --   At a = M/3, b = sqrt(8)/3*M: -2*M^2 + 2*M^2 + 0 = 0!!
  --   IT IS LITERALLY >= 0 WHENEVER b >= (M/3)!!
  --   And when b <= M/3: 3*(a + b) - M <= 3*(M/3 + M/3) - M = M => (3*(a+b) - M)^2 <= M^2 <= 8*M^2!!
  rcases Int.le_total M (3 * b) with hb_big | hb_small
  · -- Case 1: 3 * b >= M (so 6 * (M - 3*a) * b >= 2 * (M - 3*a) * M = 2*M^2 - 6*M*a!)
    have hdiff : 0 ≤ M - 3 * a := by omega
    have hmul : (M - 3 * a) * M ≤ (M - 3 * a) * (3 * b) := Int.mul_le_mul_of_nonneg_left hb_big hdiff
    have hexp :
        8 * (M * M) - (3 * (a + b) - M) * (3 * (a + b) - M)
        = 9 * (M * M - a * a - b * b) + 2 * ((M - 3 * a) * (3 * b) - (M - 3 * a) * M) := by
      have c1 : (3 * (a + b) - M) * (3 * (a + b) - M) =
          9 * (a * a) + 18 * (a * b) + 9 * (b * b) - 6 * (a * M) - 6 * (b * M) + M * M := by
        have s1 : 3 * (a + b) = 3 * a + 3 * b := Int.mul_add 3 a b
        rw [s1]
        have s2 : (3 * a + 3 * b - M) * (3 * a + 3 * b - M) =
            (3 * a + 3 * b) * (3 * a + 3 * b) - (3 * a + 3 * b) * M - M * (3 * a + 3 * b) + M * M := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        have s3 : (3 * a + 3 * b) * (3 * a + 3 * b) = 9 * (a * a) + 18 * (a * b) + 9 * (b * b) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have p1 : (3 * a) * (3 * a) = 9 * (a * a) := by
            rw [Int.mul_assoc 3 a (3 * a), Int.mul_left_comm a 3 a, ← Int.mul_assoc 3 3 (a * a)]; rfl
          have p2 : (3 * b) * (3 * b) = 9 * (b * b) := by
            rw [Int.mul_assoc 3 b (3 * b), Int.mul_left_comm b 3 b, ← Int.mul_assoc 3 3 (b * b)]; rfl
          have p3 : (3 * a) * (3 * b) = 9 * (a * b) := by
            rw [Int.mul_assoc 3 a (3 * b), Int.mul_left_comm a 3 b, ← Int.mul_assoc 3 3 (a * b)]; rfl
          have p4 : (3 * b) * (3 * a) = 9 * (a * b) := by
            rw [Int.mul_comm (3 * b) (3 * a), p3]
          rw [p1, p2, p3, p4]; omega
        have s4 : (3 * a + 3 * b) * M = 3 * (a * M) + 3 * (b * M) := by
          rw [Int.add_mul, Int.mul_assoc 3 a M, Int.mul_assoc 3 b M]
        have s5 : M * (3 * a + 3 * b) = 3 * (a * M) + 3 * (b * M) := by
          rw [Int.mul_comm M (3 * a + 3 * b), s4]
        rw [s2, s3, s4, s5]; omega
      have c2 : (M - 3 * a) * (3 * b) = 3 * (b * M) - 9 * (a * b) := by
        rw [Int.sub_mul, Int.mul_comm M (3 * b), ← Int.mul_assoc 3 b M, Int.mul_assoc 3 b M]
        have p3 : (3 * a) * (3 * b) = 9 * (a * b) := by
          rw [Int.mul_assoc 3 a (3 * b), Int.mul_left_comm a 3 b, ← Int.mul_assoc 3 3 (a * b)]; rfl
        rw [p3]
      have c3 : (M - 3 * a) * M = M * M - 3 * (a * M) := by
        rw [Int.sub_mul, Int.mul_assoc 3 a M]
      rw [c1, c2, c3]; omega
    omega
  · -- Case 2: 3 * b <= M, so -M <= 3*(a + b) - M <= M, hence (3*(a+b) - M)^2 <= M^2 <= 8*M^2!
    have hlo : -M ≤ 3 * (a + b) - M := by omega
    have hhi : 3 * (a + b) - M ≤ M := by omega
    have hprod : 0 ≤ (M - (3 * (a + b) - M)) * (M + (3 * (a + b) - M)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hdiff_sq : (M - (3 * (a + b) - M)) * (M + (3 * (a + b) - M)) =
        M * M - (3 * (a + b) - M) * (3 * (a + b) - M) := by
      let u := 3 * (a + b) - M
      change (M - u) * (M + u) = M * M - u * u
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u M]; omega
    have hM2 : 0 ≤ M * M := sq_nonneg_int M
    omega
