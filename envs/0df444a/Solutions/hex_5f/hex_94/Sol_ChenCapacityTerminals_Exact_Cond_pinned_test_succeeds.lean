-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.pinned_test_succeeds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:52:36.928732+00:00
-- url     : https://prove2.me/submissions/032e41c7-3e23-4343-af8b-c40f3a06da93

import Theorems.hex_6b.hex_f0.Thm_ChenCapacityTerminals_Exact_terminal_expansion
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Theorems.hex_dc.hex_c4.Thm_ChenCapacityTerminals_Exact_Cond_conditioned_iff_root_flow

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L) (ht : 1 ≤ t)
    (hc : LegalConstruction G r d L b t c) (hlower : RootLowerBound G r L)
    -- any pinned set A containing the terminals P
    (A : Finset ℕ) (hA : c.terminals G r ((L : ℝ) / (4 * d)) b t ⊆ A) :
    -- the surviving region and the graph obtained by identifying A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    let η : ℝ := (L : ℝ) / ((terminalCoefficient G.vertices.card d : ℝ) * t)
    -- every remaining sink side keeps its original capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... the contracted graph is conditioned at rate η ...
    Conditioned R r b η ∧
    -- ... and the one-flow conditioning test succeeds
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      ∀ v ∈ R.vertices \ {r},
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = η * b v := by
  intro C R η
  have hV : G.Valid := hG.1
  have hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head := fun e he => (hG.2.2.2.1 e he).1
  have hrC : r ∉ C := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_singleton_self r))
  have hcutR : ∀ X ⊆ C, cut R X = cut G X := (redirect_restriction G r C b hV hrC).1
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
  have hCd : (0 : ℝ) < (terminalCoefficient G.vertices.card d : ℝ) := by
    unfold terminalCoefficient; push_cast; positivity
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hCt : (0 : ℝ) < (terminalCoefficient G.vertices.card d : ℝ) * t := by positivity
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hη : 0 ≤ η := div_nonneg hLR.le hCt.le
  have hexp := (terminal_expansion G r d L b t c hG hd hdn hL ht hc).1 hlower
  have hcond : Conditioned R r b η := by
    intro X hX
    have hXC : X ⊆ C := by
      intro x hx
      have := hX hx
      rw [mem_sdiff, mem_insert, mem_singleton] at this
      rcases this.1 with h | h
      · exact absurd h this.2
      · exact h
    rw [hcutR X hXC]
    have hXT : X ⊆ G.vertices \ (c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r}) := by
      intro x hx
      have hx' := hXC hx
      rw [mem_sdiff, mem_union] at hx' ⊢
      refine ⟨hx'.1, ?_⟩
      rintro (h | h)
      · exact hx'.2 (Or.inl (hA h))
      · exact hx'.2 (Or.inr h)
    have h := hexp X hXT
    simp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ hCt]
    rw [le_div_iff₀ hLR] at h
    linarith
  exact ⟨hcutR, hcond, (Cond.conditioned_iff_root_flow R r hRV hRloop (mem_insert_self _ _) b η hη).mp
    hcond⟩
