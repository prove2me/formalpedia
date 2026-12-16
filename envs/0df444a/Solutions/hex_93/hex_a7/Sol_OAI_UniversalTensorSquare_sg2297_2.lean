-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2297
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:40.246974+00:00
-- url     : https://prove2.me/submissions/5a2bf218-1710-4e68-9474-8ff9725814e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,1,1,1] [3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg590

end UniversalTensorSquare
end
end OAI
