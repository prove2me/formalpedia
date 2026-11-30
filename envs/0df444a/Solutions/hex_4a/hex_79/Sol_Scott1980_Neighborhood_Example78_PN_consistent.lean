-- Prove2me | solution 1 for Scott1980.Neighborhood.Example78.PN_consistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:00.917179+00:00
-- url     : https://prove2.me/submissions/21c5e69b-2954-429c-af23-9896a153d528

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example78
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood.Example78
theorem _root_.solution (n m : ℕ) : ∃ k, nbhd k ⊆ nbhd n ∩ nbhd m :=
  ⟨myLor n m, (nbhd_inter n m).symm.subset⟩
end Scott1980.Neighborhood.Example78
