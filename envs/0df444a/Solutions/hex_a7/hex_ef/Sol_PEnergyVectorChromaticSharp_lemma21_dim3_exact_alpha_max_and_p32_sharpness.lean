-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.lemma21_dim3_exact_alpha_max_and_p32_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:24:44.58293+00:00
-- url     : https://prove2.me/submissions/3be0ffbe-cdb3-403f-9ef4-485aee680719

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution
    (S a b c y alpha t : Int)
    (hS : 0 < S) (hc : 0 ≤ c) (hab : a + b ≤ S) (hy0 : 0 ≤ y) (hy2 : 2 * y ≤ S)
    (hrow1 : (S + y) * a + (2 * S - y) * b - S * S = S * alpha)
    (hrow2 : (S + y) * a - (S - 2 * y) * c = y * (S + alpha))
    (ht0 : 0 ≤ t) (ht2 : 2 * t ≤ S) :
    (alpha * (S * S + 2 * S * y - 2 * (y * y)) ≤ S * (S * S - S * y + y * y)) ∧
    ((S * S + 2 * (t * t)) * (S * S * S - 3 * S * (t * t) + 2 * (t * t * t))
        - S * S * S * (S * S - t * t)
      = 2 * (t * t * t) * (S - t) * (S - 2 * t)) ∧
    (0 ≤ 2 * (t * t * t) * (S - t) * (S - 2 * t)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Step 1: From hrow2 and c >= 0, S - 2y >= 0 => y(S + alpha) <= (S + y) a
    have hc_term : 0 ≤ (S - 2 * y) * c := Int.mul_nonneg (by omega) hc
    have ha_lb : y * (S + alpha) ≤ (S + y) * a := by omega
    -- Step 2: From hab (b <= S - a) and 2 S - y >= 0:
    have hb_ub : (2 * S - y) * b ≤ (2 * S - y) * (S - a) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    -- So S * alpha <= (S + y) a + (2 S - y)(S - a) - S^2 = S(S - y) - (S - 2 y) a
    have hstep1 : S * alpha ≤ S * (S - y) - (S - 2 * y) * a := by
      have hid : (S + y) * a + (2 * S - y) * (S - a) - S * S = S * (S - y) - (S - 2 * y) * a := by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
        have c1 : S * y = y * S := Int.mul_comm S y
        have c2 : 2 * S * S = 2 * (S * S) := by ac_rfl
        have c3 : 2 * S * a = 2 * (S * a) := by ac_rfl
        have c4 : 2 * y * a = 2 * (y * a) := by ac_rfl
        rw [c1, c2, c3, c4]; omega
      omega
    -- Multiply by (S + y) > 0:
    have hSy_pos : 0 < S + y := by omega
    have hstep2 : (S + y) * (S * alpha) ≤ (S + y) * (S * (S - y) - (S - 2 * y) * a) :=
      Int.mul_le_mul_of_nonneg_left hstep1 (by omega)
    have hstep3 : (S - 2 * y) * (y * (S + alpha)) ≤ (S - 2 * y) * ((S + y) * a) :=
      Int.mul_le_mul_of_nonneg_left ha_lb (by omega)
    -- Combine: (S + y) S alpha + (S - 2y) y (S + alpha) <= (S + y) S (S - y)
    have hcomb : (S + y) * (S * alpha) + (S - 2 * y) * (y * (S + alpha)) ≤ (S + y) * (S * (S - y)) := by
      rw [Int.mul_sub] at hstep2
      have eq_a : (S + y) * ((S - 2 * y) * a) = (S - 2 * y) * ((S + y) * a) := by ac_rfl
      omega
    -- Rearrange: LHS = alpha * (S^2 + 2 S y - 2 y^2) + (S - 2 y) * (y * S)
    -- and RHS - (S - 2 y) * (y * S) = S * (S^2 - S y + y^2)!
    have hlhs : (S + y) * (S * alpha) + (S - 2 * y) * (y * (S + alpha)) =
        alpha * (S * S + 2 * S * y - 2 * (y * y)) + (S - 2 * y) * (y * S) := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have a1 : S * (S * alpha) = alpha * (S * S) := by ac_rfl
      have a2 : y * (S * alpha) = alpha * (S * y) := by ac_rfl
      have a3 : S * (y * alpha) = alpha * (S * y) := by ac_rfl
      have a4 : 2 * y * (y * alpha) = alpha * (2 * (y * y)) := by ac_rfl
      have a5 : alpha * (2 * S * y) = 2 * (alpha * (S * y)) := by ac_rfl
      rw [a1, a2, a3, a4, a5]; omega
    have hrhs : (S + y) * (S * (S - y)) - (S - 2 * y) * (y * S) =
        S * (S * S - S * y + y * y) := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have b1 : S * (S * S) = S * (S * S) := rfl
      have b2 : S * (S * y) = S * (S * y) := rfl
      have b3 : y * (S * S) = S * (S * y) := by ac_rfl
      have b4 : y * (S * y) = S * (y * y) := by ac_rfl
      have b5 : S * (y * S) = S * (S * y) := by ac_rfl
      have b6 : 2 * y * (y * S) = 2 * (S * (y * y)) := by ac_rfl
      rw [b3, b4, b5, b6]; omega
    omega
  · -- Exact polynomial miracle: (S^2 + 2 t^2)(S^3 - 3 S t^2 + 2 t^3) - S^3(S^2 - t^2) = 2 t^3(S - t)(S - 2 t)
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have c1 : S * S * (S * S * S) = S * S * S * (S * S) := by ac_rfl
    have c2 : S * S * (3 * S * (t * t)) = 3 * (S * S * S * (t * t)) := by ac_rfl
    have c3 : S * S * (2 * (t * t * t)) = 2 * (S * S * (t * t * t)) := by ac_rfl
    have c4 : 2 * (t * t) * (S * S * S) = 2 * (S * S * S * (t * t)) := by ac_rfl
    have c5 : 2 * (t * t) * (3 * S * (t * t)) = 6 * (S * (t * t * t * t)) := by ac_rfl
    have c6 : 2 * (t * t) * (2 * (t * t * t)) = 4 * (t * t * t * t * t) := by ac_rfl
    have c7 : 2 * (t * t * t) * S * S = 2 * (S * S * (t * t * t)) := by ac_rfl
    have c8 : 2 * (t * t * t) * t * S = 2 * (S * (t * t * t * t)) := by ac_rfl
    have c9 : 2 * (t * t * t) * S * (2 * t) = 4 * (S * (t * t * t * t)) := by ac_rfl
    have c10 : 2 * (t * t * t) * t * (2 * t) = 4 * (t * t * t * t * t) := by ac_rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]; omega
  · have ht3 : 0 ≤ t * t * t := Int.mul_nonneg (Int.mul_nonneg ht0 ht0) ht0
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
