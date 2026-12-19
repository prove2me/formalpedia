-- Prove2me | solution 1 for ChoresWMMS.dual_approximation_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:41:04.157351+00:00
-- url     : https://prove2.me/submissions/bd02f3ee-45f6-4468-81cb-ef1165d4964e

import Theorems.hex_b8.hex_b5.Thm_ChoresWMMS_geometric_grid_search

open ChoresWMMS

theorem solution (n : ℕ) (L W δ ε : ℝ) (hL : 0 ≤ L) (hLW : L ≤ W) (hWn : W ≤ n * L)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (acc : ℕ → Prop) [DecidablePred acc]
    (hcomplete : ∀ k, W ≤ L * (1 + δ) ^ k → acc k)
    (hsound : ∀ k, acc k → W ≤ (1 + ε) * (L * (1 + δ) ^ k)) :
    ∃ k : ℕ, k ≤ ⌈((n : ℝ) - 1) / δ⌉₊ ∧ acc k ∧ (∀ k' < k, ¬ acc k') ∧
      W ≤ (1 + ε) * (L * (1 + δ) ^ k) ∧
      (1 + ε) * (L * (1 + δ) ^ k) ≤ (1 + ε) * (1 + δ) * W := by
  obtain ⟨k0, hk0, hW0, hup0⟩ := geometric_grid_search n L W δ hL hLW hWn hδ
  have hex : ∃ k, acc k := ⟨k0, hcomplete k0 hW0⟩
  set k := Nat.find hex with hkdef
  have hkk0 : k ≤ k0 := Nat.find_min' hex (hcomplete k0 hW0)
  refine ⟨k, le_trans hkk0 hk0, Nat.find_spec hex, fun k' hk' => Nat.find_min hex hk',
    hsound k (Nat.find_spec hex), ?_⟩
  have hmono : L * (1 + δ) ^ k ≤ L * (1 + δ) ^ k0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hkk0) hL
  calc (1 + ε) * (L * (1 + δ) ^ k) ≤ (1 + ε) * (L * (1 + δ) ^ k0) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
    _ ≤ (1 + ε) * ((1 + δ) * W) := mul_le_mul_of_nonneg_left hup0 (by linarith)
    _ = (1 + ε) * (1 + δ) * W := by ring
