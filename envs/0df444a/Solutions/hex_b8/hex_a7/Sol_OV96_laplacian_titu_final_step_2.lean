-- Prove2me | solution 2 for OV96.laplacian_titu_final_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:19:19.679509+00:00
-- url     : https://prove2.me/submissions/04c1ce2d-19ee-4947-a98e-f6238575b5fe

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n T S L : Int)
    (_hn : 0 < n) (hT : 0 < T) (hTri : T ≤ 2 * S) (hTitu : 4 * (S * S) ≤ L * ((n - 1) * T + T)) :
    T ≤ n * L := by
  have hD : (n - 1) * T + T = n * T := by
    rw [Int.sub_mul, Int.one_mul]; omega
  rw [hD] at hTitu
  have hS : T * T ≤ 4 * (S * S) := by
    have h1 : T * T ≤ (2 * S) * (2 * S) :=
      Int.mul_le_mul hTri hTri (by omega) (by omega)
    have h2 : (2 * S) * (2 * S) = 4 * (S * S) := by
      calc (2 * S) * (2 * S) = (2 * S * 2) * S := by rw [← Int.mul_assoc]
        _ = (2 * (2 * S)) * S := by rw [Int.mul_comm (2 * S) 2]
        _ = (4 * S) * S := by rw [← Int.mul_assoc]; rfl
        _ = 4 * (S * S) := by rw [Int.mul_assoc]
    omega
  have hLT : T * T ≤ L * (n * T) := by omega
  have hswap : L * (n * T) = (n * L) * T := by
    calc L * (n * T) = (L * n) * T := by rw [← Int.mul_assoc]
      _ = (n * L) * T := by rw [Int.mul_comm L n]
  rw [hswap] at hLT
  rcases Int.le_total T (n * L) with hle | hge
  · exact hle
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · have hmul : (n * L) * T < T * T := Int.mul_lt_mul_of_pos_right hlt hT
      omega
    · omega
