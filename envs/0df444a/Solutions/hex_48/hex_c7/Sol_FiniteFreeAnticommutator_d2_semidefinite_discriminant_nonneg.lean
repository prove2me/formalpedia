-- Prove2me | solution 1 for FiniteFreeAnticommutator.d2_semidefinite_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:39:59.054959+00:00
-- url     : https://prove2.me/submissions/cc543b1a-23e6-4227-b802-cd64961536de

import Theorems.hex_64.hex_8c.Thm_FiniteFreeAnticommutator_d2_discriminant_identity
import Theorems.hex_8f.hex_04.Thm_FiniteFreeAnticommutator_mul_nonneg_of_nonneg
import Theorems.hex_17.hex_31.Thm_FiniteFreeAnticommutator_sq_nonneg

open FiniteFreeAnticommutator

theorem solution (a1 a2 b1 b2 k c : Int)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (ha : 0 ≤ a1 * a2) :
    let s1 := a1 + a2
    let s2 := a1 * a2
    let t1 := b1 + b2
    let t2 := b1 * b2
    0 ≤ k * ((s1 * s1) * (t1 * t1) - 16 * s2 * t2) +
        c * (((a1 - a2) * (a1 - a2)) * ((b1 - b2) * (b1 - b2))) := by
  dsimp only
  rw [d2_discriminant_identity]
  have h1 : 0 ≤ (a1 - a2) * (a1 - a2) := sq_nonneg (a1 - a2)
  have h2 : 0 ≤ (b1 + b2) * (b1 + b2) := sq_nonneg (b1 + b2)
  have h3 : 0 ≤ (b1 - b2) * (b1 - b2) := sq_nonneg (b1 - b2)
  have hterm1 : 0 ≤ (a1 - a2) * (a1 - a2) * ((b1 + b2) * (b1 + b2)) :=
    mul_nonneg_of_nonneg h1 h2
  have hterm2 : 0 ≤ 4 * (a1 * a2) * ((b1 - b2) * (b1 - b2)) :=
    mul_nonneg_of_nonneg (by omega) h3
  have hbase : 0 ≤ k * ((a1 - a2) * (a1 - a2) * ((b1 + b2) * (b1 + b2)) +
      4 * (a1 * a2) * ((b1 - b2) * (b1 - b2))) :=
    mul_nonneg_of_nonneg hk (by omega)
  have hdef : 0 ≤ c * (((a1 - a2) * (a1 - a2)) * ((b1 - b2) * (b1 - b2))) :=
    mul_nonneg_of_nonneg hc (mul_nonneg_of_nonneg h1 h3)
  omega
