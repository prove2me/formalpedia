-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30420
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:27.60971+00:00
-- url     : https://prove2.me/submissions/0410325c-1855-4fd5-a64b-10e726fa0151

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_6e.hex_08.Thm_OAI_UniversalTensorSquare_sg10304

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,5,5,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10304

end UniversalTensorSquare
end
end OAI
