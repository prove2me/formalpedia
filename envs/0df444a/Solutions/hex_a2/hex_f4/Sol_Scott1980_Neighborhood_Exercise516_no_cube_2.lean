-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.no_cube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:06:38.07214+00:00
-- url     : https://prove2.me/submissions/ccb203ac-b72b-4ded-b5cd-e1b8db84a60d

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
import Theorems.hex_8d.hex_62.Thm_Scott1980_Neighborhood_Exercise516_no_overlap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (i p : ℕ) (hp : 1 ≤ p) :
    ¬ ∀ k, k < 2 * p → tm (i + k) = tm (i + p + k) := by
  intro hcube
  exact no_overlap p i ⟨hp, fun k hk => hcube k (by omega)⟩
end Scott1980.Neighborhood.Exercise516
