-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1753
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:39.966073+00:00
-- url     : https://prove2.me/submissions/397193d2-a10f-45a3-ae67-bd0fd2a6f1ef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_14.hex_bf.Thm_OAI_UniversalTensorSquare_sg1358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1,1] [6,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1358

end UniversalTensorSquare
end
end OAI
