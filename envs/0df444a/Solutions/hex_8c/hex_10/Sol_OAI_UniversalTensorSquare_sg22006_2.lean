-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:15.964749+00:00
-- url     : https://prove2.me/submissions/6d1a1ec1-b4eb-4a7d-9aae-4a2bc2bd6b56

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_93.hex_5e.Thm_OAI_UniversalTensorSquare_sg7396

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7396

end UniversalTensorSquare
end
end OAI
