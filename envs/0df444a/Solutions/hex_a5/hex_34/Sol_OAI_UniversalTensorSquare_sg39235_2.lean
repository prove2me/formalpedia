-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39235
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:50.236966+00:00
-- url     : https://prove2.me/submissions/40f555cd-8cac-4d20-9310-fc550368a1bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_ff.hex_7e.Thm_OAI_UniversalTensorSquare_sg17736

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,5,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17736

end UniversalTensorSquare
end
end OAI
