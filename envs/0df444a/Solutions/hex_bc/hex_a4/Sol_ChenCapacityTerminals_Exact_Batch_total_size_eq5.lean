-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.total_size_eq5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:33.609911+00:00
-- url     : https://prove2.me/submissions/a6e2500f-f0e1-41d5-a4db-7e3e7b23fbf1

import Theorems.hex_26.hex_e9.Thm_ChenCapacityTerminals_Exact_Batch_batching_depth_charge
import Theorems.hex_4c.hex_b8.Thm_ChenCapacityTerminals_Exact_bisection_depth

set_option autoImplicit false

open Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (MD a : ℝ) (ha : 0 ≤ a)
    -- depths 0..D of the recursion; c i is the active list size at depth i, halved at each split
    (D : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = k) (hsplit : ∀ i < D, 2 ≤ c i ∧ c (i + 1) ≤ c i - c i / 2)
    -- the nonempty calls at depth l, with their numbers of surviving labels j C
    {ι : Type} (calls : ℕ → Finset ι) (j : ι → ℕ)
    (hJ : ∀ l, (calls l).sum j ≤ k) (hC : ∀ l, (calls l).card ≤ k)
    -- flow-network size at each depth: the root call O(M_D + k), later depths
    -- k terminal arcs plus two instances of size 1 + (U/η) j_C per call
    (cost : ℕ → ℝ) (hcost0 : cost 0 ≤ MD + k)
    (hcost : ∀ l, 1 ≤ l → cost l ≤ k + 2 * (calls l).sum fun C => (1 + a * j C)) :
    -- total size (5): O(M_D + k (1 + U/η)(1 + log k))
    D ≤ Nat.clog 2 k ∧
    ((range (D + 1)).sum cost ≤ MD + 3 * k * (1 + a) * (1 + Nat.clog 2 k)) := by
  have hD : D ≤ Nat.clog 2 k := ChenCapacityTerminals.Exact.bisection_depth k D c hc0 hsplit
  refine ⟨hD, ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hper : ∀ l, 1 ≤ l → cost l ≤ 3 * k * (1 + a) := by
    intro l hl
    obtain ⟨-, -, h2⟩ := ChenCapacityTerminals.Exact.Batch.batching_depth_charge k hk (fun _ => 0)
      (Nat.zero_le _) (fun _ => Nat.zero_le _) (calls l) j a ha (hJ l) (hC l)
    have := hcost l hl
    nlinarith
  rw [sum_range_succ']
  have hrest : ((range D).sum fun i => cost (i + 1)) ≤ (range D).sum fun _ => 3 * k * (1 + a) :=
    sum_le_sum fun i _ => hper (i + 1) (Nat.succ_pos i)
  rw [sum_const, card_range, nsmul_eq_mul] at hrest
  have hDR : (D : ℝ) ≤ Nat.clog 2 k := by exact_mod_cast hD
  have hpos : 0 ≤ 3 * (k : ℝ) * (1 + a) := by positivity
  have h1 : (D : ℝ) * (3 * k * (1 + a)) ≤ (Nat.clog 2 k : ℝ) * (3 * k * (1 + a)) :=
    mul_le_mul_of_nonneg_right hDR hpos
  have h2 : (k : ℝ) ≤ 3 * k * (1 + a) := by nlinarith
  nlinarith
