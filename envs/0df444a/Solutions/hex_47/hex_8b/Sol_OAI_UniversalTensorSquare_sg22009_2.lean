-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22009
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:16.09778+00:00
-- url     : https://prove2.me/submissions/a50f8e47-0460-4dd8-8766-7ab98161eccc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_5f.hex_a6.Thm_OAI_UniversalTensorSquare_sg7353

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,5,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7353

end UniversalTensorSquare
end
end OAI
