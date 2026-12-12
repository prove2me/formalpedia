-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.bn_quotient_trace_det_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:33:19.191599+00:00
-- url     : https://prove2.me/submissions/60b33179-467b-4235-8e2e-d4232e28a874

import Theorems.hex_2f.hex_80.Thm_CartanKillingDeligneQuantumRicci_mul_pos_of_pos
import Theorems.hex_13.hex_af.Thm_CartanKillingDeligneQuantumRicci_sq_nonneg_int

open CartanKillingDeligneQuantumRicci

theorem solution (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let D := 4 * n * (2 * n - 3) * P
    let q00D := 24 * n5 - 80 * n4 + 58 * n3 + 14 * n2 - 3 * n - 4
    let q01D := -4 * (n - 2) * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q10D := -2 * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q11D := 2 * (4 * n5 - 14 * n4 + 22 * n3 - 5 * n2 - 19 * n + 8)
    let trN := 16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4
    let detN := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    q00D + q11D = (2 * n - 3) * trN ∧
    q00D * q11D - q01D * q10D = 2 * n * (2 * n - 3) * P * detN ∧
    D > 0 ∧ trN > 0 ∧ detN > 0 ∧
    (q00D - q11D) * (q00D - q11D) + 4 * q01D * q10D > 0 := by
  dsimp only
  have hm : n - 3 ≥ 0 := by omega
  let m := n - 3
  have hn_eq : n = m + 3 := by omega
  have hm2 : m * m ≥ 0 := sq_nonneg_int m
  have hm3 : m * m * m ≥ 0 := Int.mul_nonneg hm2 hm
  have hm4 : (m * m) * (m * m) ≥ 0 := Int.mul_nonneg hm2 hm2
  have hm5 : (m * m) * (m * m) * m ≥ 0 := Int.mul_nonneg hm4 hm
  have hm6 : (m * m * m) * (m * m * m) ≥ 0 := Int.mul_nonneg hm3 hm3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · have hP : 2 * (n * n) - 2 * n - 1 = 2 * (m * m) + 10 * m + 11 := by rw [hn_eq]; grind
    have hPpos : 2 * (n * n) - 2 * n - 1 > 0 := by omega
    have hD1 : 4 * n * (2 * n - 3) > 0 := mul_pos_of_pos (by omega) (by omega)
    exact mul_pos_of_pos hD1 hPpos
  · have htr : 16 * ((n * n) * (n * n)) - 30 * (n * n * n) + 6 * (n * n) + 11 * n - 4
        = 16 * ((m * m) * (m * m)) + 162 * (m * m * m) + 600 * (m * m) + 965 * m + 569 := by
      rw [hn_eq]; grind
    omega
  · have hdet : (n - 1) * (24 * (((n * n) * (n * n)) * n) - 96 * ((n * n) * (n * n))
        + 98 * (n * n * n) + 22 * (n * n) - 67 * n + 20)
        = 24 * ((m * m * m) * (m * m * m)) + 312 * ((m * m) * (m * m) * m)
          + 1634 * ((m * m) * (m * m)) + 4412 * (m * m * m)
          + 6463 * (m * m) + 4845 * m + 1438 := by
      rw [hn_eq]; grind
    omega
  · let F := 4 * ((n * n) * (n * n)) - 2 * (n * n * n) - 4 * (n * n) - 3 * n + 2
    have hF : F = 4 * ((m * m) * (m * m)) + 46 * (m * m * m) + 194 * (m * m) + 351 * m + 227 := by
      dsimp only [F]; rw [hn_eq]; grind
    have hFpos : F > 0 := by omega
    have hFsq : F * F > 0 := mul_pos_of_pos hFpos hFpos
    have h1 : 32 * (n - 2) > 0 := by omega
    have hprod_pos : 32 * (n - 2) * (F * F) > 0 := mul_pos_of_pos h1 hFsq
    have hprod_eq : 4 * (-4 * (n - 2) * F) * (-2 * F) = 32 * (n - 2) * (F * F) := by grind
    dsimp only [F] at hprod_eq hprod_pos
    have hsq0 : ((24 * (((n * n) * (n * n)) * n) - 80 * ((n * n) * (n * n)) + 58 * (n * n * n)
        + 14 * (n * n) - 3 * n - 4)
        - 2 * (4 * (((n * n) * (n * n)) * n) - 14 * ((n * n) * (n * n)) + 22 * (n * n * n)
        - 5 * (n * n) - 19 * n + 8))
        * ((24 * (((n * n) * (n * n)) * n) - 80 * ((n * n) * (n * n)) + 58 * (n * n * n)
        + 14 * (n * n) - 3 * n - 4)
        - 2 * (4 * (((n * n) * (n * n)) * n) - 14 * ((n * n) * (n * n)) + 22 * (n * n * n)
        - 5 * (n * n) - 19 * n + 8)) ≥ 0 := sq_nonneg_int _
    omega
