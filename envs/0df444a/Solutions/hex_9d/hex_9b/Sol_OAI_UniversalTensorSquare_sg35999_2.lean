-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35999
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:54.16399+00:00
-- url     : https://prove2.me/submissions/e000c969-0cb7-4eb7-8e71-cb04b1438cb3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_00.hex_84.Thm_OAI_UniversalTensorSquare_sg17405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,6,5,5,5,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17405

end UniversalTensorSquare
end
end OAI
