-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.full_groups_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:50.134254+00:00
-- url     : https://prove2.me/submissions/c6a3a8cf-4f83-4c4a-be86-c61b0762d3e1

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (d : ℕ) (L : List (List ℕ)) (t : List ℕ) (hL : ∀ l ∈ L, l.length = d)
    (ht : t.length < d) :
    -- a sorted tail list made of consecutive blocks of exactly d tails, followed by fewer than d
    -- leftover tails, has the blocks themselves as its full groups
    fullGroups d (L.flatten ++ t) = L.map List.toFinset := by
  induction L with
  | nil =>
    simp only [List.flatten_nil, List.nil_append, List.map_nil, fullGroups]
    rw [Nat.div_eq_of_lt ht]; rfl
  | cons l L ih =>
    have hl := hL l List.mem_cons_self
    have ih' := ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))
    have hd : 0 < d := by omega
    unfold fullGroups at ih' ⊢
    have hlen : ((l :: L).flatten ++ t).length / d = (L.flatten ++ t).length / d + 1 := by
      simp only [List.flatten_cons, List.append_assoc, List.length_append, hl]
      rw [Nat.add_comm d, Nat.add_div_right _ hd]
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    congr 1
    · simp [List.flatten_cons, List.append_assoc, List.take_append_of_le_length, hl]
    · rw [← ih']
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, List.flatten_cons, List.append_assoc]
      rw [Nat.succ_mul, Nat.add_comm (i * d) d, ← List.drop_drop, List.drop_left' hl]
