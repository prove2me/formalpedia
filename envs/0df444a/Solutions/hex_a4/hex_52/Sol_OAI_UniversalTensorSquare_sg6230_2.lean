-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6230
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:45.143929+00:00
-- url     : https://prove2.me/submissions/ed0661a9-42ef-4ca3-9cc9-581ba7e267d2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [5,5,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
