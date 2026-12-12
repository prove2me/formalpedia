-- Prove2me | solution 2 for QuantumMarginalMonogamy.concurrence_exponent_critical_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:06:39.012806+00:00
-- url     : https://prove2.me/submissions/45de5ac8-4913-4389-8bc2-68022dcafae9

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_3e.hex_bf.Thm_QuantumMarginalMonogamy_sq_nonneg
import Theorems.hex_2a.hex_29.Thm_QuantumMarginalMonogamy_sq_pos

open QuantumMarginalMonogamy

theorem solution
    (n s eps : Int) (hn : 3 ≤ n) (heps : 0 < eps) (hsmall : 4 * eps < s) :
    let c1sq := 4 * eps * (s - eps) * (n - 1) ^ 2
    let cjsq := 4 * eps * ((n - 1) * s - eps)
    c1sq < (n - 1) * cjsq ∧
    (n - 1) * cjsq ^ 2 < c1sq ^ 2 := by
  intro c1sq cjsq
  have h1_id : (n - 1) * cjsq - c1sq = 4 * eps ^ 2 * (n - 1) * (n - 2) := by grind
  have heps2 : 0 < eps ^ 2 := sq_pos heps
  have hpos1 : 0 < 4 * eps ^ 2 * (n - 1) * (n - 2) := by
    have hm1 : 0 < (n - 1) * (n - 2) := Int.mul_pos (by omega) (by omega)
    have hm2 : 0 < eps ^ 2 * ((n - 1) * (n - 2)) := Int.mul_pos heps2 hm1
    have : 4 * eps ^ 2 * (n - 1) * (n - 2) = 4 * (eps ^ 2 * ((n - 1) * (n - 2))) := by grind
    omega
  have h2_id :
      c1sq ^ 2 - (n - 1) * cjsq ^ 2
        = 16 * eps ^ 2 * (n - 1) * ((n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2) := by
    grind
  have hcore : 0 < 2 * (s - eps) ^ 2 - s ^ 2 := by
    have hid : 2 * (s - eps) ^ 2 - s ^ 2 = s * (s - 4 * eps) + 2 * eps ^ 2 := by grind
    have hs_pos : 0 < s := by omega
    have hsp : 0 < s * (s - 4 * eps) := Int.mul_pos hs_pos (by omega)
    omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnm1_sq : 0 < (n - 1) ^ 2 := sq_pos hnm1_pos
  have hstep1 : 2 * (n - 1) ^ 2 * (s - eps) ^ 2 ≤ (n - 1) ^ 3 * (s - eps) ^ 2 := by
    have hid : (n - 1) ^ 3 * (s - eps) ^ 2 - 2 * (n - 1) ^ 2 * (s - eps) ^ 2
                 = (n - 3) * ((n - 1) ^ 2 * (s - eps) ^ 2) := by grind
    have hsq : 0 ≤ (s - eps) ^ 2 := sq_nonneg (s - eps)
    have hm1 : 0 ≤ (n - 1) ^ 2 * (s - eps) ^ 2 := Int.mul_nonneg (by omega) hsq
    have hm2 : 0 ≤ (n - 3) * ((n - 1) ^ 2 * (s - eps) ^ 2) := Int.mul_nonneg (by omega) hm1
    omega
  have hstep2 : (n - 1) ^ 2 * s ^ 2 < 2 * (n - 1) ^ 2 * (s - eps) ^ 2 := by
    have hid : 2 * (n - 1) ^ 2 * (s - eps) ^ 2 - (n - 1) ^ 2 * s ^ 2
                 = (n - 1) ^ 2 * (2 * (s - eps) ^ 2 - s ^ 2) := by grind
    have hp : 0 < (n - 1) ^ 2 * (2 * (s - eps) ^ 2 - s ^ 2) := Int.mul_pos hnm1_sq hcore
    omega
  have hstep3 : ((n - 1) * s - eps) ^ 2 < (n - 1) ^ 2 * s ^ 2 := by
    have hid : (n - 1) ^ 2 * s ^ 2 - ((n - 1) * s - eps) ^ 2 = eps * (2 * (n - 1) * s - eps) := by
      grind
    have hns : 2 * s ≤ (n - 1) * s := by
      have : (n - 1) * s - 2 * s = (n - 3) * s := by grind
      have : 0 ≤ (n - 3) * s := Int.mul_nonneg (by omega) (by omega)
      omega
    have h2ns : 2 * (n - 1) * s = 2 * ((n - 1) * s) := by grind
    have hp : 0 < eps * (2 * (n - 1) * s - eps) := Int.mul_pos heps (by omega)
    omega
  have hbracket : 0 < (n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2 := by omega
  have hcoeff : 0 < 16 * eps ^ 2 * (n - 1) := by
    have hm : 0 < eps ^ 2 * (n - 1) := Int.mul_pos heps2 hnm1_pos
    have : 16 * eps ^ 2 * (n - 1) = 16 * (eps ^ 2 * (n - 1)) := by grind
    omega
  have hpos2 : 0 < (16 * eps ^ 2 * (n - 1)) * ((n - 1) ^ 3 * (s - eps) ^ 2 - ((n - 1) * s - eps) ^ 2) :=
    Int.mul_pos hcoeff hbracket
  exact ⟨by omega, by omega⟩
