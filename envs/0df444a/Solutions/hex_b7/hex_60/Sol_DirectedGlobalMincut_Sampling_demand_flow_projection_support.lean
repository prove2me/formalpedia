-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.demand_flow_projection_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:05:08.155582+00:00
-- url     : https://prove2.me/submissions/6cf732c7-3bba-40e3-a7dd-c9bbe6cb5b0a

import Mathlib
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_79.hex_6a.Thm_DirectedGlobalMincut_Sampling_demand_flow_projection
import Theorems.hex_2e.hex_06.Thm_DirectedGlobalMincut_Sampling_support_mixing_indegree_two_real

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) :
    (∀ v, v ≠ r → ∑ e ∈ G.enteringArcs {v}, (incidence T e + warmProjection G r T g e) = 2) ∧
      ∀ e, warmProjection G r T g e ≠ 0 →
        e ∈ G.arcs ∧ G.tail e ≠ G.head e ∧ G.head e ≠ r := by
  have hP := demand_flow_projection G r T q g hg
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      obtain ⟨A, -, -, -⟩ := hT
      exact Fin.elim0 A.root
    · exact h
  have hE : ∑ e, warmProjection G r T g e = (n : ℝ) - 1 := by
    rw [hP.2.2.1, Nat.cast_sub hn]; simp
  have hc : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, (incidence T e + warmProjection G r T g e) :=
    fun S hS => claim_4_1 G r T hT q g hg S hS
  have H := support_mixing_indegree_two_real G r T hT _ hP.1 hE hc
  exact ⟨H.1, fun e he => H.2 e (Or.inr he)⟩
