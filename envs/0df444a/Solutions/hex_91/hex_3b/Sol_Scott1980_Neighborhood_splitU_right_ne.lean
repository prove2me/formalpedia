-- Prove2me | solution 1 for Scott1980.Neighborhood.splitU_right_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:16.38465+00:00
-- url     : https://prove2.me/submissions/77a25d8c-4492-4b2c-89d8-8e7128b6eb49

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_ab.hex_25.Thm_Scott1980_Neighborhood_UX_splitULeft
import Theorems.hex_cb.hex_d5.Thm_Scott1980_Neighborhood_splitU_disjoint

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : UX (splitURight n) ≠ UX n := by
  intro hEq
  have hYsub : UX (splitULeft n) ⊆ UX (splitURight n) := by
    rw [hEq, UX_splitULeft]; exact Set.inter_subset_left
  have hYempty : UX (splitULeft n) ⊆ (∅ : Set ℚ) := by
    rw [← splitU_disjoint n]; exact Set.subset_inter subset_rfl hYsub
  exact (U_mem_UX (splitULeft n)).2.1.ne_empty (Set.subset_empty_iff.mp hYempty)
end Scott1980.Neighborhood
