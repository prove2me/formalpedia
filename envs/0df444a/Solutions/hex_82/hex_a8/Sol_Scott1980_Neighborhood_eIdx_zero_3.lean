-- Prove2me | solution 3 for Scott1980.Neighborhood.eIdx_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:06.201294+00:00
-- url     : https://prove2.me/submissions/6a7a8cdf-654e-4a1b-b857-f0c9d67f98b0

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
theorem solution : eIdx P 0 = P.masterIdx := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold eIdx; try unfold P.masterIdx; first | rfl | simp_all | ring | omega | grind | aesop)
