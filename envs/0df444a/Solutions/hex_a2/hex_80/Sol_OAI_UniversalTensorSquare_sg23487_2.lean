-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23487
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:59.72091+00:00
-- url     : https://prove2.me/submissions/3cb0fc21-3bb0-4cbd-9155-9d5e6b980fd4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d2.hex_02.Thm_OAI_UniversalTensorSquare_sg6157
import Theorems.hex_00.hex_5e.Thm_OAI_UniversalTensorSquare_sg7648

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6157 _root_.OAI.UniversalTensorSquare.sg7648

end UniversalTensorSquare
end
end OAI
