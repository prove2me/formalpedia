-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30324
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:18.43406+00:00
-- url     : https://prove2.me/submissions/3893e3bb-86e3-4110-acc9-f14c4677c1a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_98.hex_68.Thm_OAI_UniversalTensorSquare_sg8441
import Theorems.hex_a0.hex_f8.Thm_OAI_UniversalTensorSquare_sg10495

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,3,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8441 _root_.OAI.UniversalTensorSquare.sg10495

end UniversalTensorSquare
end
end OAI
