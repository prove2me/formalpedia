-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.tmList_le_tElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:04:30.243128+00:00
-- url     : https://prove2.me/submissions/ac407590-2767-49cc-86fb-49dcd0abd4f2

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_0c.hex_9e.Thm_Scott1980_Neighborhood_Exercise516_iterElem_succ_eq
import Theorems.hex_fd.hex_65.Thm_Scott1980_Neighborhood_Exercise516_tmList_prefix
import Theorems.hex_7f.hex_e8.Thm_Scott1980_Neighborhood_Exercise516_expand_iterate_eq
import Theorems.hex_53.hex_8e.Thm_Scott1980_Neighborhood_Exercise516_iterElem_le_fixElement
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (n : ℕ) : strBot (tmList n) ≤ tElt := by
  have hpre : tmList n <+: expand^[n] [false] := by
    rw [expand_iterate_eq]; exact tmList_prefix (Nat.le_of_lt (Nat.lt_two_pow_self))
  calc strBot (tmList n) ≤ strBot (expand^[n] [false]) :=
        strBot_le_strBot_iff.mpr hpre
    _ = tmOp.iterElem (n + 1) := (iterElem_succ_eq n).symm
    _ ≤ tElt := iterElem_le_fixElement tmOp (n + 1)
end Scott1980.Neighborhood.Exercise516
