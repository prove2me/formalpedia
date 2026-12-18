-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31541
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:28.883059+00:00
-- url     : https://prove2.me/submissions/9e1bbb47-9d85-4e3e-8bad-5f6c6ddb8cc0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_ea.hex_dd.Thm_OAI_UniversalTensorSquare_sg10292

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,8,5,4,4,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10292

end UniversalTensorSquare
end
end OAI
