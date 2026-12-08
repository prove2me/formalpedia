-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise723.mem_compl_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:22.6438+00:00
-- url     : https://prove2.me/submissions/5787c56f-350f-44ae-9bee-f25865ca2783

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
import Theorems.hex_21.hex_e7.Thm_Scott1980_Neighborhood_Exercise514_tag_nil
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_nil


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise723
open Scott1980.Neighborhood Example78 NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise513 (tri num numP unnum nextCell numP_unnum)
open Scott1980.Neighborhood.Exercise514 (tag tag_nil tag_cons Fun Fun_mono entries
  num_succ_left_gt tag_injective)
theorem solution {n x : ℕ} : x ∈ (nbhd n)ᶜ ↔ n.testBit x = true := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold nbhd; try unfold n.testBit; try unfold true; first | tauto | simp_all | grind | aesop)
