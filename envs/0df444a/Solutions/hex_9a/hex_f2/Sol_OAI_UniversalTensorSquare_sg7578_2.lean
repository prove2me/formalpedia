-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7578
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:21.409497+00:00
-- url     : https://prove2.me/submissions/9f42905a-da16-4382-92fa-8507f8eb7bfb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1330

end UniversalTensorSquare
end
end OAI
