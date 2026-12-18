-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11882
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:16.808135+00:00
-- url     : https://prove2.me/submissions/464cf67f-e55c-4a21-83a0-e5721a819406

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_e6.hex_fc.Thm_OAI_UniversalTensorSquare_sg7256

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,1] [2,1,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg7256

end UniversalTensorSquare
end
end OAI
