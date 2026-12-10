-- Prove2me | solution 1 for GrassmannianExcessCore.cubic_slice_all_d_ge_4_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:33:24.342188+00:00
-- url     : https://prove2.me/submissions/0cae3f35-231a-47a1-8f1f-e21562aed29e

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem solution (d : Int) (hd : 4 ≤ d) :
    let u := d - 4
    (sixDeltaCubic d (d + 1) = u * u * u * u + 17 * (u * u * u) + 92 * (u * u) + 160 * u) ∧
    (0 ≤ sixDeltaCubic d (d + 1)) ∧
    (5 ≤ d → 270 ≤ sixDeltaCubic d (d + 1)) := by
  dsimp only
  have hid :
      sixDeltaCubic d (d + 1) =
      (d - 4) * (d - 4) * (d - 4) * (d - 4) +
      17 * ((d - 4) * (d - 4) * (d - 4)) +
      92 * ((d - 4) * (d - 4)) +
      160 * (d - 4) := by
    unfold sixDeltaCubic; grind
  have ht : 0 ≤ d - 4 := by omega
  have ht2 : 0 ≤ (d - 4) * (d - 4) := Int.mul_nonneg ht ht
  have ht3 : 0 ≤ (d - 4) * (d - 4) * (d - 4) := Int.mul_nonneg ht2 ht
  have ht4 : 0 ≤ (d - 4) * (d - 4) * (d - 4) * (d - 4) := Int.mul_nonneg ht3 ht
  refine ⟨hid, by omega, ?_⟩
  intro hd5
  have h1 : 1 ≤ d - 4 := by omega
  have h2 : 1 ≤ (d - 4) * (d - 4) := by
    have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ d - 4); omega
  have h3 : 1 ≤ (d - 4) * (d - 4) * (d - 4) := by
    have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (d - 4) * (d - 4)); omega
  have h4 : 1 ≤ (d - 4) * (d - 4) * (d - 4) * (d - 4) := by
    have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (d - 4) * (d - 4) * (d - 4)); omega
  omega
