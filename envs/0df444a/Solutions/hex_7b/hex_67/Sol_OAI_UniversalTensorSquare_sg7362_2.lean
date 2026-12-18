-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7362
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:36.857724+00:00
-- url     : https://prove2.me/submissions/79607c01-59ba-4a04-b102-242701ff2a34

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_50.hex_08.Thm_OAI_UniversalTensorSquare_sg2891
import Theorems.hex_53.hex_0c.Thm_OAI_UniversalTensorSquare_sg68

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,5,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2891 _root_.OAI.UniversalTensorSquare.sg68

end UniversalTensorSquare
end
end OAI
