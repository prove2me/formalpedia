-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7365
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.00527+00:00
-- url     : https://prove2.me/submissions/28286acd-b5f8-4c00-90a9-17dfc6bcc42c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,5,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg373 _root_.OAI.UniversalTensorSquare.sg1767

end UniversalTensorSquare
end
end OAI
