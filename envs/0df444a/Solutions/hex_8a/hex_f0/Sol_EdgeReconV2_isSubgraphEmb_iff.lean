-- Prove2me | solution 1 for EdgeReconV2.isSubgraphEmb_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:25:44.438008+00:00
-- url     : https://prove2.me/submissions/299bec32-7f79-4650-9cfc-3d2d21ecaf13

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_3d.hex_f5.Thm_EdgeReconV2_mem_graphEdgeList

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {n : Nat} (F G : SimpleGraph n) (π : Perm n) :
    IsSubgraphEmb F G π = true ↔
    ∀ u v : Fin n, F.adj u v = true → G.adj (π.fwd u) (π.fwd v) = true := by
  unfold IsSubgraphEmb
  rw [List.all_eq_true]
  constructor
  · intro h u v huv
    have hne : u ≠ v := fun heq => by subst heq; rw [F.loopless] at huv; cases huv
    by_cases hlt : u.val < v.val
    · exact h (u, v) ((mem_graphEdgeList F (u, v)).mpr ⟨hlt, huv⟩)
    · have hgt : v.val < u.val := by
        have : u.val ≠ v.val := fun hv => hne (Fin.ext hv); omega
      have hvu := h (v, u) ((mem_graphEdgeList F (v, u)).mpr ⟨hgt, by rw [F.symm]; exact huv⟩)
      rw [G.symm]; exact hvu
  · intro h e he
    exact h e.1 e.2 ((mem_graphEdgeList F e).mp he).2
