-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.pinned_pair_flow_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:03.331098+00:00
-- url     : https://prove2.me/submissions/cff61709-0ff3-4de8-80be-3e67ea418d82

import Theorems.hex_0c.hex_37.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_min_cut
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (r : ℕ)
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y)
    -- every previously pinned vertex lies outside S, and t ∈ S is tested
    (A : Finset ℕ) (hAS : Disjoint A S) (t : ℕ) (htS : t ∈ S) :
    -- the contraction of A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- one r-to-t flow in the contraction, whose minimum shore X is a global rooted optimum
    ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      (∀ v ∈ R.vertices, v ≠ r → v ≠ t →
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 0) ∧
      (R.vertices.sum fun u => g u t) - (R.vertices.sum fun w => g t w) = cut G S ∧
      X ⊆ C ∧ t ∈ X ∧ RootSide G r X ∧ cut G X = cut G S ∧
      ∀ Y, RootSide G r Y → cut G X ≤ cut G Y := by
  intro C R
  obtain ⟨hSV, -, hrS⟩ := hS
  have hrC : r ∉ C := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_singleton_self r))
  have hSC : S ⊆ C := by
    intro x hx
    rw [mem_sdiff, mem_union, mem_singleton]
    refine ⟨hSV hx, ?_⟩
    rintro (h | h)
    · exact disjoint_left.mp hAS h hx
    · exact hrS (h ▸ hx)
  have htC : t ∈ C := hSC htS
  have hrt : r ≠ t := fun h => hrC (h ▸ htC)
  have hcutR : ∀ X ⊆ C, cut R X = cut G X := (redirect_restriction G r C (fun _ => 0) hV hrC).1
  have hRV : R.Valid := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨a, ⟨ha, hah⟩, rfl⟩ := he
    refine ⟨?_, mem_insert_of_mem hah, (hV a ha).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRloop : ∀ e ∈ R.arcs, e.tail ≠ e.head := by
    intro e he
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨a, ⟨ha, hah⟩, rfl⟩ := he
    dsimp only
    split_ifs with h
    · exact hloop a ha
    · intro hra
      exact hrC (hra ▸ hah)
  obtain ⟨val, g, X, hbd, hcons, hval, hXside, hcutX, hmin⟩ :=
    Oracle.pair_max_flow_min_cut R hRV hRloop r t (mem_insert_self _ _) (mem_insert_of_mem htC) hrt
  obtain ⟨⟨hXR, hXne, hrX⟩, htX⟩ := hXside
  have hXC : X ⊆ C := by
    intro x hx
    have := hXR hx
    rw [mem_insert] at this
    rcases this with h | h
    · exact absurd (h ▸ hx) hrX
    · exact h
  have hXroot : RootSide G r X := ⟨fun x hx => (mem_sdiff.mp (hXC hx)).1, hXne, hrX⟩
  have hSR : PairSide R r t S :=
    ⟨⟨fun x hx => mem_insert_of_mem (hSC hx), ⟨t, htS⟩, hrS⟩, htS⟩
  have hle : cut G X ≤ cut G S := by
    rw [← hcutR X hXC, ← hcutR S hSC, hcutX]
    exact hmin S hSR
  have hge : cut G S ≤ cut G X := hSopt X hXroot
  have heq : cut G X = cut G S := le_antisymm hle hge
  refine ⟨g, X, hbd, hcons, ?_, hXC, htX, hXroot, heq, fun Y hY => hle.trans (hSopt Y hY)⟩
  rw [hval, ← hcutX, hcutR X hXC, heq]
