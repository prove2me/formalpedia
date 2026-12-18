-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:18.463431+00:00
-- url     : https://prove2.me/submissions/512c92ad-1ff7-4de0-8738-ff43f932c3c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_4c.hex_6d.Thm_OAI_UniversalTensorSquare_sg11498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,4,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6900 _root_.OAI.UniversalTensorSquare.sg11498

end UniversalTensorSquare
end
end OAI
