-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11278
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:43.014887+00:00
-- url     : https://prove2.me/submissions/052e30d7-38d4-4b47-b429-4c3547f558c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,2,1,1,1,1,1,1,1,1,1] [4,4,4,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1756 _root_.OAI.UniversalTensorSquare.sg1330

end UniversalTensorSquare
end
end OAI
