-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_inner_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:03:55.799439+00:00
-- url     : https://prove2.me/submissions/343eb392-9d31-41b2-a895-0c1649868dd5

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_d4.hex_f1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_cauchy_schwarz_2d
import Theorems.hex_25.hex_41.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_int_sq_nonneg

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b x y q R2 R2_in : Int) (hq : 0 < q) (hR_in : 0 ≤ R2_in)
    (hin : x * x + y * y ≤ R2_in * (q * q))
    (hgap : 0 ≤ 2 * R2 - 2 * R2_in - 1)
    (hsq : 8 * R2_in ≤ (2 * R2 - 2 * R2_in - 1) * (2 * R2 - 2 * R2_in - 1))
    (hx : -(q) ≤ 2 * a * q - 2 * x ∧ 2 * a * q - 2 * x ≤ q)
    (hy : -(q) ≤ 2 * b * q - 2 * y ∧ 2 * b * q - 2 * y ≤ q) :
    a * a + b * b ≤ R2 := by
  let dx := 2 * a * q - 2 * x
  let dy := 2 * b * q - 2 * y
  have hdx2 : dx * dx ≤ q * q := by
    have h1 : 0 ≤ (q - dx) * (q + dx) := Int.mul_nonneg (by omega) (by omega)
    have hid : (q - dx) * (q + dx) = q * q - dx * dx := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q dx]; omega
    omega
  have hdy2 : dy * dy ≤ q * q := by
    have h1 : 0 ≤ (q - dy) * (q + dy) := Int.mul_nonneg (by omega) (by omega)
    have hid : (q - dy) * (q + dy) = q * q - dy * dy := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q dy]; omega
    omega
  have hexp : 4 * (a * a + b * b) * (q * q) =
      4 * (x * x + y * y) + 4 * (x * dx + y * dy) + (dx * dx + dy * dy) := by
    have ha' : 2 * a * q = 2 * x + dx := by omega
    have hb' : 2 * b * q = 2 * y + dy := by omega
    have h1 : (2 * a * q) * (2 * a * q) = 4 * (a * a) * (q * q) := by
      calc (2 * a * q) * (2 * a * q) = (2 * 2) * (a * a) * (q * q) := by ac_rfl
        _ = 4 * (a * a) * (q * q) := rfl
    have h2 : (2 * b * q) * (2 * b * q) = 4 * (b * b) * (q * q) := by
      calc (2 * b * q) * (2 * b * q) = (2 * 2) * (b * b) * (q * q) := by ac_rfl
        _ = 4 * (b * b) * (q * q) := rfl
    have h3 : (2 * x + dx) * (2 * x + dx) = 4 * (x * x) + 4 * (x * dx) + dx * dx := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : 2 * x * (2 * x) = 4 * (x * x) := by
        calc 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
          _ = 4 * (x * x) := rfl
      have p2 : 2 * x * dx = 2 * (x * dx) := by ac_rfl
      have p3 : dx * (2 * x) = 2 * (x * dx) := by ac_rfl
      rw [p1, p2, p3]; omega
    have h4 : (2 * y + dy) * (2 * y + dy) = 4 * (y * y) + 4 * (y * dy) + dy * dy := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : 2 * y * (2 * y) = 4 * (y * y) := by
        calc 2 * y * (2 * y) = (2 * 2) * (y * y) := by ac_rfl
          _ = 4 * (y * y) := rfl
      have p2 : 2 * y * dy = 2 * (y * dy) := by ac_rfl
      have p3 : dy * (2 * y) = 2 * (y * dy) := by ac_rfl
      rw [p1, p2, p3]; omega
    rw [Int.mul_add, Int.add_mul, ← h1, ← h2, ha', hb', h3, h4, Int.mul_add 4 (x * x), Int.mul_add 4 (x * dx)]
    omega
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have hcs := cauchy_schwarz_2d x y dx dy
  have hcs2 : (x * dx + y * dy) * (x * dx + y * dy) ≤ (R2_in * (q * q)) * (2 * (q * q)) := by
    have h1 : (x * x + y * y) * (dx * dx + dy * dy) ≤ (R2_in * (q * q)) * (2 * (q * q)) :=
      Int.mul_le_mul hin (by omega) (Int.add_nonneg (int_sq_nonneg dx) (int_sq_nonneg dy))
        (Int.mul_nonneg hR_in (Int.le_of_lt hq2_pos))
    exact Int.le_trans hcs h1
  let G := (2 * R2 - 2 * R2_in - 1) * (q * q)
  have hG_nonneg : 0 ≤ G := Int.mul_nonneg hgap (Int.le_of_lt hq2_pos)
  have h4xy_le : 2 * (x * dx + y * dy) ≤ G := by
    by_cases hle : 2 * (x * dx + y * dy) ≤ G
    · exact hle
    · exfalso
      have hlt : G < 2 * (x * dx + y * dy) := by omega
      have hpos : 0 < 2 * (x * dx + y * dy) := by omega
      have hsq_le : (2 * (x * dx + y * dy)) * (2 * (x * dx + y * dy)) ≤ G * G := by
        have h1 : (2 * (x * dx + y * dy)) * (2 * (x * dx + y * dy)) =
            4 * ((x * dx + y * dy) * (x * dx + y * dy)) := by
          calc (2 * (x * dx + y * dy)) * (2 * (x * dx + y * dy))
              = (2 * 2) * ((x * dx + y * dy) * (x * dx + y * dy)) := by ac_rfl
            _ = 4 * ((x * dx + y * dy) * (x * dx + y * dy)) := rfl
        have h2 : 4 * ((R2_in * (q * q)) * (2 * (q * q))) =
            (8 * R2_in) * ((q * q) * (q * q)) := by
          calc 4 * ((R2_in * (q * q)) * (2 * (q * q)))
              = (4 * 2 * R2_in) * ((q * q) * (q * q)) := by ac_rfl
            _ = (8 * R2_in) * ((q * q) * (q * q)) := rfl
        have h3 : G * G =
            ((2 * R2 - 2 * R2_in - 1) * (2 * R2 - 2 * R2_in - 1)) * ((q * q) * (q * q)) := by
          change ((2 * R2 - 2 * R2_in - 1) * (q * q)) * ((2 * R2 - 2 * R2_in - 1) * (q * q)) = _
          ac_rfl
        have hstepA : 4 * ((x * dx + y * dy) * (x * dx + y * dy)) ≤
            (8 * R2_in) * ((q * q) * (q * q)) := by
          rw [← h2]
          exact Int.mul_le_mul_of_nonneg_left hcs2 (by omega)
        have hstepB : (8 * R2_in) * ((q * q) * (q * q)) ≤
            ((2 * R2 - 2 * R2_in - 1) * (2 * R2 - 2 * R2_in - 1)) * ((q * q) * (q * q)) :=
          Int.mul_le_mul_of_nonneg_right hsq
            (Int.mul_nonneg (Int.le_of_lt hq2_pos) (Int.le_of_lt hq2_pos))
        rw [h1, h3]
        exact Int.le_trans hstepA hstepB
      have hsq_gt : G * G < (2 * (x * dx + y * dy)) * (2 * (x * dx + y * dy)) := by
        have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hG_nonneg
        have h2 := Int.mul_lt_mul_of_pos_right hlt hpos
        exact Int.lt_of_le_of_lt h1 h2
      omega
  have hbound : 4 * (a * a + b * b) * (q * q) ≤ 4 * R2 * (q * q) := by
    have h4in : 4 * (x * x + y * y) ≤ 4 * R2_in * (q * q) := by
      have := Int.mul_le_mul_of_nonneg_left hin (show (0 : Int) ≤ 4 by omega)
      have heq : 4 * (R2_in * (q * q)) = 4 * R2_in * (q * q) := by ac_rfl
      rw [heq] at this; exact this
    have h2G : 2 * G = 4 * R2 * (q * q) - 4 * R2_in * (q * q) - 2 * (q * q) := by
      change 2 * ((2 * R2 - 2 * R2_in - 1) * (q * q)) = _
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub]
      have p1 : 2 * (2 * R2 * (q * q)) = 4 * R2 * (q * q) := by ac_rfl
      have p2 : 2 * (2 * R2_in * (q * q)) = 4 * R2_in * (q * q) := by ac_rfl
      rw [p1, p2]
    omega
  have h4q_pos : 0 < 4 * (q * q) := Int.mul_pos (by omega) hq2_pos
  have h1 : (a * a + b * b) * (4 * (q * q)) ≤ R2 * (4 * (q * q)) := by
    have hl : (a * a + b * b) * (4 * (q * q)) = 4 * (a * a + b * b) * (q * q) := by ac_rfl
    have hr : R2 * (4 * (q * q)) = 4 * R2 * (q * q) := by ac_rfl
    rw [hl, hr]; exact hbound
  exact Int.le_of_mul_le_mul_right h1 h4q_pos
