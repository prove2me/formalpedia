-- Prove2me | solution 1 for HypergraphBlowupCore.hypergraph_blowup_counting_and_link_recursion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:16:28.947885+00:00
-- url     : https://prove2.me/submissions/7e8b5900-15bc-4ff8-96f3-b7b0d10767a4

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution (k h e t : Nat) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    -- (i) Blow-up edge count scales multiplicatively by t^k with t^k >= t
    (t ≤ t ^ k) ∧
    (e * t ≤ e * t ^ k) ∧
    -- (ii) Splitting one coordinate extracts t copies of the (k-1)-uniform link blow-up
    (e * t ^ k = t * (e * t ^ (k - 1))) ∧
    -- (iii) Distinct-vertex blow-up requires h * t vertices, and for any budget N >= h * t,
    --       t^k <= (N / h)^k whenever h >= 1!
    (∀ N : Nat, 1 ≤ h → h * t ≤ N → t ^ k ≤ (N / h) ^ k) := by
  have htk_ge : t ≤ t ^ k := by
    have : t ^ 1 ≤ t ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have hsplit : t ^ k = t * t ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
  refine ⟨htk_ge, Nat.mul_le_mul_left e htk_ge, ?_, ?_⟩
  · rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm e t, Nat.mul_assoc]
  · intro N hh hle
    have hdiv : t ≤ N / h := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm]
      exact hle
    exact Nat.pow_le_pow_left hdiv k
