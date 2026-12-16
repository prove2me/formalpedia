-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4857
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:54.187213+00:00
-- url     : https://prove2.me/submissions/2a996a2b-c0f8-4b67-b8a2-b240542ccd60

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1] [6,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
