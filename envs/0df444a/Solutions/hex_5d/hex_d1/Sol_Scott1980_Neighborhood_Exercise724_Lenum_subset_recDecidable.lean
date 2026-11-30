-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.Lenum_subset_recDecidable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:58.745606+00:00
-- url     : https://prove2.me/submissions/7f694e6c-d5cb-42a0-9e67-27c85d4d3351

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_b7.hex_e6.Thm_Scott1980_Neighborhood_Exercise724_primrec_LenumSubsetChar
import Theorems.hex_32.hex_ea.Thm_Scott1980_Neighborhood_Exercise724_LenumSubsetChar_le_one
import Theorems.hex_e1.hex_76.Thm_Scott1980_Neighborhood_Exercise724_Lenum_subset_char_eq_one_iff
import Theorems.hex_b7.hex_dd.Thm_P2M_Domain_Recursive_RecDecidable__of_paired_zero_one_char_59c0bca6a0ac


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution : RecDecidable₂ (fun n m => Lenum n ⊆ Lenum m) :=
  RecDecidable₂.of_paired_zero_one_char primrec_LenumSubsetChar
    (fun t => by have := LenumSubsetChar_le_one t; omega)
    Lenum_subset_char_eq_one_iff
end Scott1980.Neighborhood.Exercise724
