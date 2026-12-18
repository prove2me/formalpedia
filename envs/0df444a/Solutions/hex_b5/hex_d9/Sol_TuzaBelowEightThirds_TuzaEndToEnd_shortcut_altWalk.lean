-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.shortcut_altWalk
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:21.793526+00:00
-- url     : https://prove2.me/submissions/d8852ccc-c6ec-4632-b6e2-1ba642677dc3

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {α β : Type*}

theorem solution [DecidableEq α] {R : α → β → Prop} {M : Finset (α × β)}
    {n : ℕ} {a : Fin (n + 1) → α} {b : Fin n → β}
    (hw : IsAltWalk R M n a b) {i j : Fin (n + 1)} (hij : i < j) (heq : a i = a j) :
    ∃ (m : ℕ) (a' : Fin (m + 1) → α) (b' : Fin m → β),
      m < n ∧ IsAltWalk R M m a' b' ∧ a' (Fin.last m) = a (Fin.last n) := by
  have hlt_val : i.1 < j.1 := hij
  have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
  let d : ℕ := j.1 - i.1
  have hd_def : d = j.1 - i.1 := rfl
  let m : ℕ := n - d
  have hm_def : m = n - d := rfl
  have hm_lt : m < n := by omega
  have hmd : m + d = n := by omega
  let a' : Fin (m + 1) → α := fun k =>
    if hk : k.1 ≤ i.1 then a ⟨k.1, by omega⟩ else a ⟨k.1 + d, by omega⟩
  let b' : Fin m → β := fun k =>
    if hk : k.1 < i.1 then b ⟨k.1, by omega⟩ else b ⟨k.1 + d, by omega⟩
  refine ⟨m, a', b', hm_lt, ⟨?_, ?_⟩, ?_⟩
  · simp only [a', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hw.1
  · intro k
    have hk_lt_m : k.1 < m := k.2
    by_cases hki : k.1 < i.1
    · have hk1 : k.1 + 1 ≤ i.1 := by omega
      have ha_cs : a' k.castSucc = a (⟨k.1, by omega⟩ : Fin n).castSucc := by
        simp only [a', Fin.val_castSucc, le_of_lt hki, ↓reduceDIte]
        rfl
      have hb_k : b' k = b ⟨k.1, by omega⟩ := by
        simp only [b', hki, ↓reduceDIte]
      have ha_s : a' k.succ = a (⟨k.1, by omega⟩ : Fin n).succ := by
        simp only [a', Fin.val_succ, hk1, ↓reduceDIte]
        rfl
      rw [ha_cs, hb_k, ha_s]
      exact hw.2 ⟨k.1, by omega⟩
    · by_cases hkeq : k.1 = i.1
      · have hk_le : k.1 ≤ i.1 := by omega
        have hk1_gt : ¬ (k.1 + 1 ≤ i.1) := by omega
        have hj_lt_n : j.1 < n := by omega
        have ha_cs : a' k.castSucc = a j := by
          simp only [a', Fin.val_castSucc, hk_le, ↓reduceDIte]
          have : (⟨k.1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hkeq
          rw [this, heq]
        have hb_k : b' k = b ⟨j.1, hj_lt_n⟩ := by
          simp only [b', hki, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only
          omega
        have ha_s : a' k.succ = a (⟨j.1, hj_lt_n⟩ : Fin n).succ := by
          simp only [a', Fin.val_succ, hk1_gt, ↓reduceDIte]
          congr 1
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [ha_cs, hb_k, ha_s]
        have hstep := hw.2 ⟨j.1, hj_lt_n⟩
        have hcs_eq : (⟨j.1, hj_lt_n⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [hcs_eq] at hstep
        exact hstep
      · have hk_gt : ¬ (k.1 ≤ i.1) := by omega
        have hk1_gt : ¬ (k.1 + 1 ≤ i.1) := by omega
        have hkd_lt_n : k.1 + d < n := by omega
        have ha_cs : a' k.castSucc = a (⟨k.1 + d, hkd_lt_n⟩ : Fin n).castSucc := by
          simp only [a', Fin.val_castSucc, hk_gt, ↓reduceDIte]
          rfl
        have hb_k : b' k = b ⟨k.1 + d, hkd_lt_n⟩ := by
          simp only [b', hki, ↓reduceDIte]
        have ha_s : a' k.succ = a (⟨k.1 + d, hkd_lt_n⟩ : Fin n).succ := by
          simp only [a', Fin.val_succ, hk1_gt, ↓reduceDIte]
          congr 1
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [ha_cs, hb_k, ha_s]
        exact hw.2 ⟨k.1 + d, hkd_lt_n⟩
  · by_cases hmi : m ≤ i.1
    · have hmeq : m = i.1 := by omega
      have hjeq : j.1 = n := by omega
      simp only [a', Fin.val_last, hmi, ↓reduceDIte]
      have hi_eq : (⟨m, by omega⟩ : Fin (n + 1)) = i := Fin.ext hmeq
      have hj_eq : j = Fin.last n := Fin.ext hjeq
      rw [hi_eq, heq, hj_eq]
    · simp only [a', Fin.val_last, hmi, ↓reduceDIte]
      congr 1
      exact Fin.ext hmd
