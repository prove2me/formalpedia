-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Greedy.greedy_pigeonhole_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:29.453764+00:00
-- url     : https://prove2.me/submissions/a72bc3d5-58b7-40d6-bfb8-9f330055ac37

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ)
    (groups : Finset (Finset V)) (hcard : ∀ G ∈ groups, G.card = d) :
    -- some vertex hits at least h d / n of the h uncovered full groups ...
    ∃ v : V, groups.card * d ≤ Fintype.card V * (groups.filter fun G => v ∈ G).card ∧
      -- ... so choosing it leaves h' groups with h' n ≤ h (n - d)
      (groups.filter fun G => v ∉ G).card * Fintype.card V ≤
        groups.card * (Fintype.card V - d) := by
  -- double counting the incidences
  have hdc : (univ.sum fun v : V => (groups.filter fun G => v ∈ G).card) = groups.card * d := by
    have : (univ.sum fun v : V => (groups.filter fun G => v ∈ G).card) =
        groups.sum fun G => G.card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro G _
      simp
    rw [this, sum_congr rfl hcard, sum_const, smul_eq_mul]
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset V)
    (fun v => (groups.filter fun G => v ∈ G).card) univ_nonempty
  have hle : groups.card * d ≤ Fintype.card V * (groups.filter fun G => v ∈ G).card := by
    rw [← hdc, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => hv w (mem_univ w)
  refine ⟨v, hle, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := groups) (fun G => v ∈ G)
  have hcovle : (groups.filter fun G => v ∈ G).card ≤ groups.card := card_filter_le _ _
  -- h' n = h n - cov n ≤ h n - h d
  have : (groups.filter fun G => v ∉ G).card * Fintype.card V + groups.card * d ≤
      groups.card * Fintype.card V := by
    have e : (groups.filter fun G => v ∉ G).card = groups.card -
        (groups.filter fun G => v ∈ G).card := by omega
    rw [e, Nat.sub_mul]
    have : (groups.filter fun G => v ∈ G).card * Fintype.card V ≤ groups.card * Fintype.card V :=
      Nat.mul_le_mul_right _ hcovle
    rw [mul_comm (Fintype.card V)] at hle
    omega
  rw [Nat.mul_sub]
  omega
