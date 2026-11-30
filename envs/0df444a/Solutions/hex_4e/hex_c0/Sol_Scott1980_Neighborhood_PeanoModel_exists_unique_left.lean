-- Prove2me | solution 1 for Scott1980.Neighborhood.PeanoModel.exists_unique_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:57:48.030915+00:00
-- url     : https://prove2.me/submissions/609f07e9-6717-484e-affb-0df12ee10d7e

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Theorems.hex_28.hex_9a.Thm_Scott1980_Neighborhood_PeanoModel_Graph_swap
import Theorems.hex_c0.hex_83.Thm_Scott1980_Neighborhood_PeanoModel_exists_unique_right

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}
namespace Scott1980.Neighborhood.PeanoModel
theorem _root_.solution (P : PeanoModel M) (Q : PeanoModel N) (n : N) :
    ∃! m, Graph P Q m n := by
  obtain ⟨m, hm, huniq⟩ := exists_unique_right Q P n
  exact ⟨m, hm.swap, fun y hy => huniq y hy.swap⟩
end Scott1980.Neighborhood.PeanoModel
