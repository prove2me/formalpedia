-- Prove2me | solution 1 for LeeHildebrand2026.pricing_infeasible_of_undominated_subset
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:16:14.450001+00:00
-- url     : https://prove2.me/submissions/2b6d250b-37dc-4e29-9ff7-95026d288ded

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution {a b : ℕ} (M : Fin a → Fin b → ℝ)
    (S : Finset (Fin a)) (hU : ∀ x, ¬ StrictlyDominated M x → x ∈ S) :
    ¬ PricingFeasible M S := by
  rintro ⟨x, hxS, μ, hμ, hle⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => rowPay M k μ) ⟨x, Finset.mem_univ _⟩
  have hdom : ∀ z, StrictlyDominated M z → rowPay M z μ < rowPay M k μ := by
    rintro z ⟨σ, hσ, hlt⟩
    have hpos : ∃ j, 0 < μ j := by
      by_contra hc
      push_neg at hc
      have : ∑ j, μ j ≤ 0 := Finset.sum_nonpos fun j _ => hc j
      linarith [hμ.2]
    obtain ⟨j0, hj0⟩ := hpos
    calc rowPay M z μ = ∑ j, μ j * M z j := rfl
      _ < ∑ j, μ j * ∑ l, σ l * M l j :=
          Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (hμ.1 j))
            ⟨j0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt j0) hj0⟩
      _ = ∑ l, σ l * rowPay M l μ := by
          unfold rowPay
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ l, σ l * rowPay M k μ :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hk l (Finset.mem_univ _)) (hσ.1 l)
      _ = rowPay M k μ := by rw [← Finset.sum_mul, hσ.2, one_mul]
  have hkS : k ∈ S := hU k (fun hd => lt_irrefl _ (hdom k hd))
  have hxd : StrictlyDominated M x := by
    by_contra hc
    exact hxS (hU x hc)
  have h1 := hdom x hxd
  have h2 := hle k hkS
  linarith


