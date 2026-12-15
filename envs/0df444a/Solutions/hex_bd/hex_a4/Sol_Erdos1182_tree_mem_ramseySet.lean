-- Prove2me | solution 1 for Erdos1182.tree_mem_ramseySet
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:58:58.243542+00:00
-- url     : https://prove2.me/submissions/38d4d458-658d-4553-8238-1692c447b9dc

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic
import Theorems.hex_f8.hex_b1.Thm_Erdos1182_greedy_isContained
import Theorems.hex_04.hex_6b.Thm_Erdos1182_dichotomy
import Theorems.hex_11.hex_46.Thm_Erdos1182_tree_dist_ne_of_adj
import Theorems.hex_64.hex_17.Thm_Erdos1182_tree_eq_of_adj_dist_lt

section
open Finset

namespace Erdos1182

/-- In `Cᶜ`, the non-neighbours of `x` other than `x` are the `C`-neighbours of `x`. -/
lemma compl_nonnbrs {W : Type*} [Fintype W] [DecidableEq W] (C : SimpleGraph W)
    [DecidableRel C.Adj] (x : W) :
    univ.filter (fun y => y ≠ x ∧ ¬ Cᶜ.Adj x y) = univ.filter (C.Adj x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · rintro ⟨hne, h⟩; exact h (Ne.symm hne)
  · intro h; exact ⟨(C.ne_of_adj h).symm, fun _ => h⟩

section Tree

variable {V : Type*} {T : SimpleGraph V}

end Tree

end Erdos1182
end

open Finset
open Erdos1182
theorem solution {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * n - 1 ∈ RamseySet T := by
  classical
  intro C
  rcases dichotomy C T with h | h | hdeg
  · exact Or.inl h
  · exact Or.inr h
  right
  have hn : 0 < n := Fintype.card_pos_iff.mpr hT.connected.nonempty |>.trans_eq (Fintype.card_fin n)
  apply greedy_isContained T Cᶜ (fun v => T.dist ⟨0, hn⟩ v) 1 (n - 1)
  · intro u v huv; exact tree_dist_ne_of_adj hT _ huv
  · intro v
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact tree_eq_of_adj_dist_lt hT _ ha.1 hb.1 ha.2 hb.2
  · intro x; rw [compl_nonnbrs]; exact hdeg x
  · simp only [Fintype.card_fin]; lia
