-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise113.branch_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:29:01.910693+00:00
-- url     : https://prove2.me/submissions/fb46f9d4-3c80-44f8-8e81-3914c5381607

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
import Mathlib.Tactic
import Definitions.hex_49.hex_84.Def_Scott1980_Neighborhood_Exercise113
import Theorems.hex_10.hex_41.Thm_Scott1980_Neighborhood_Exercise113_prefixSeq_length
import Theorems.hex_1b.hex_dc.Thm_Scott1980_Neighborhood_Exercise113_branch_mem_iff
import Theorems.hex_42.hex_04.Thm_Scott1980_Neighborhood_Exercise113_prefix_comparable_of_mem
import Theorems.hex_6f.hex_71.Thm_Scott1980_Neighborhood_ExampleB_prepend_nil
import Theorems.hex_78.hex_b4.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iInter
import Theorems.hex_08.hex_a6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iUnion
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.ExampleB.prepend_nil
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iInter
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Scott1980.Neighborhood.Exercise113.prefixSeq_length

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise113
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Exercise113
theorem _root_.solution (p : ℕ → Bool) : B.IsTotal (branch p) := by
  intro y hy X hX
  obtain ⟨σ, rfl⟩ := y.sub hX
  have hk : y.mem (cone (prefixSeq p σ.length)) :=
    hy _ ((branch_mem_iff p).mpr ⟨σ.length, List.prefix_rfl⟩)
  rcases prefix_comparable_of_mem y hX hk with h | h
  · exact (branch_mem_iff p).mpr ⟨σ.length, h⟩
  · have hlen : (prefixSeq p σ.length).length = σ.length := prefixSeq_length p σ.length
    have hσ : prefixSeq p σ.length = σ := h.eq_of_length hlen
    exact (branch_mem_iff p).mpr ⟨σ.length, by rw [hσ]⟩
end Scott1980.Neighborhood.Exercise113
