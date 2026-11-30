-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise115.flat_no_infinite_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:46.391816+00:00
-- url     : https://prove2.me/submissions/9a728da7-6b43-4700-8b74-83804d353515

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_13.hex_f4.Thm_Scott1980_Neighborhood_Exercise115_flat_no_three_chain

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : ¬ ∃ f : ℕ → flat.Element, StrictMono f := by
  rintro ⟨f, hf⟩
  exact flat_no_three_chain
    ⟨f 0, f 1, f 2, hf (by norm_num), hf (by norm_num)⟩
end Scott1980.Neighborhood.Exercise115
