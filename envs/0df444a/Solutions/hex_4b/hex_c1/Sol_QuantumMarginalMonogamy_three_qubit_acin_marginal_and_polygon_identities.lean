-- Prove2me | solution 1 for QuantumMarginalMonogamy.three_qubit_acin_marginal_and_polygon_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:04:52.571752+00:00
-- url     : https://prove2.me/submissions/c395d4b5-0bd1-4c6e-b347-160ef93c56f7

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_3e.hex_bf.Thm_QuantumMarginalMonogamy_sq_nonneg

open QuantumMarginalMonogamy

theorem solution
    (l0 l1 l2 l3 l4 c s : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (hs : 0 < s) (hc_le : c ≤ s) :
    let D := s * (l1 * l4 - l2 * l3) ^ 2 + 2 * l1 * l2 * l3 * l4 * (s - c)
    let tau3 := 4 * s * l0 ^ 2 * l4 ^ 2
    let qA := 4 * s * l0 ^ 2 * (l2 ^ 2 + l3 ^ 2 + l4 ^ 2)
    let qB := 4 * s * l0 ^ 2 * (l3 ^ 2 + l4 ^ 2) + 4 * D
    let qC := 4 * s * l0 ^ 2 * (l2 ^ 2 + l4 ^ 2) + 4 * D
    qB + qC - qA = tau3 + 8 * D ∧
    qA + qC - qB = tau3 + 8 * s * l0 ^ 2 * l2 ^ 2 ∧
    qA + qB - qC = tau3 + 8 * s * l0 ^ 2 * l3 ^ 2 ∧
    0 ≤ D ∧ tau3 ≤ qB + qC - qA := by
  intro D tau3 qA qB qC
  have h1 : qB + qC - qA = tau3 + 8 * D := by grind
  have h2 : qA + qC - qB = tau3 + 8 * s * l0 ^ 2 * l2 ^ 2 := by grind
  have h3 : qA + qB - qC = tau3 + 8 * s * l0 ^ 2 * l3 ^ 2 := by grind
  have hsq : 0 ≤ (l1 * l4 - l2 * l3) ^ 2 := sq_nonneg (l1 * l4 - l2 * l3)
  have hterm1 : 0 ≤ s * (l1 * l4 - l2 * l3) ^ 2 := Int.mul_nonneg (by omega) hsq
  have hprod1 : 0 ≤ l1 * l2 := Int.mul_nonneg hl1 hl2
  have hprod2 : 0 ≤ l3 * l4 := Int.mul_nonneg hl3 hl4
  have hprod : 0 ≤ l1 * l2 * l3 * l4 := by
    have : l1 * l2 * l3 * l4 = (l1 * l2) * (l3 * l4) := by grind
    rw [this]
    exact Int.mul_nonneg hprod1 hprod2
  have hterm2 : 0 ≤ 2 * l1 * l2 * l3 * l4 * (s - c) := by
    have : 2 * l1 * l2 * l3 * l4 * (s - c) = 2 * ((l1 * l2 * l3 * l4) * (s - c)) := by grind
    rw [this]
    have hmul : 0 ≤ (l1 * l2 * l3 * l4) * (s - c) := Int.mul_nonneg hprod (by omega)
    omega
  have hD : 0 ≤ D := by omega
  refine ⟨h1, h2, h3, hD, by omega⟩
