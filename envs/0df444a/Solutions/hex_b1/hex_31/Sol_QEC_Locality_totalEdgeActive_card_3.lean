-- Prove2me | solution 3 for QEC.Locality.totalEdgeActive_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:38.197136+00:00
-- url     : https://prove2.me/submissions/71cad994-664e-4e09-ac92-08f62eba3aa9

import Definitions.hex_33.hex_99.Def_QEC_Locality_CorrectablePartition_EdgeDivision
import Definitions.hex_33.hex_fb.Def_QEC_Locality_SeparatorProfile_EdgeDivision
set_option autoImplicit false
open QEC QEC.Locality
universe u w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution : totalEdgeActive.card = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold totalEdgeActive.card; first | rfl | omega | ring | norm_num | simp_all | grind)
