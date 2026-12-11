-- Prove2me | solution 1 for QuantumEntanglementCatalysis.sharp_all_k_family_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:30:31.921922+00:00
-- url     : https://prove2.me/submissions/8bab8788-9ec7-49fb-bd68-89322e31fb7d

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (k a b : Int)
    (hk : 2 ≤ k) (ha : 0 < a) (hka : k * a ≤ b) :
    -- Top-entry ordering p_1 = 1/k <= 1 - t = q_1 <=> k*a <= (k - 1)*b
    k * a ≤ (k - 1) * b ∧
    -- Entry p_k = 1/k - t^2 >= t^2/2 = p_{k+1} <=> 3*k*a^2 <= 2*b^2
    3 * k * (a * a) ≤ 2 * (b * b) ∧
    -- Expanded m = k^2 prefix sums (scaled by k*b^2):
    -- S_{k^2}(p x c) = (k-1)*b^2 + (b^2 - k*a^2)
    -- S_{k^2}(q x c) = k*(b-a)^2 + k*(b-a)*a + k*a*(b-a)
    ((k - 1) * (b * b) + (b * b - k * (a * a))
      = k * (b - a) * (b - a) + k * (b - a) * a + k * a * (b - a)) ∧
    -- Common value equals k*(b^2 - a^2):
    (k * (b - a) * (b - a) + k * (b - a) * a + k * a * (b - a)
      = k * (b * b - a * a)) := by
  have hb_pos : 0 < b := by
    have h2a : 2 * a ≤ k * a := by
      have : 0 ≤ (k - 2) * a := Int.mul_nonneg (by omega) (by omega)
      grind
    omega
  have hkb : b ≤ (k - 1) * b := by
    have : 0 ≤ (k - 2) * b := Int.mul_nonneg (by omega) (by omega)
    grind
  have hka_sq : (k * a) * (k * a) ≤ b * b := by
    have h1 : 0 ≤ (b - k * a) * (b + k * a) :=
      Int.mul_nonneg (by omega) (by
        have : 0 < k * a := mul_pos_int (by omega) ha
        omega)
    have h2 : b * b - (k * a) * (k * a) = (b - k * a) * (b + k * a) := by grind
    omega
  have h3k_le : 3 * k * (a * a) ≤ 2 * ((k * a) * (k * a)) := by
    have h2k3 : 0 ≤ (2 * k - 3) * k := Int.mul_nonneg (by omega) (by omega)
    have ha2 : 0 ≤ a * a := Int.mul_nonneg (by omega) (by omega)
    have hprod : 0 ≤ ((2 * k - 3) * k) * (a * a) := Int.mul_nonneg h2k3 ha2
    have hident : 2 * ((k * a) * (k * a)) - 3 * k * (a * a) = ((2 * k - 3) * k) * (a * a) := by grind
    omega
  refine ⟨by omega, by omega, by grind, by grind⟩
