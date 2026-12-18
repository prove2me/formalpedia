-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37707
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:53.050462+00:00
-- url     : https://prove2.me/submissions/7a6ea507-c307-44d1-9a0d-84500a918d9a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_00.hex_84.Thm_OAI_UniversalTensorSquare_sg17405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,9,9,4,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17405

end UniversalTensorSquare
end
end OAI
