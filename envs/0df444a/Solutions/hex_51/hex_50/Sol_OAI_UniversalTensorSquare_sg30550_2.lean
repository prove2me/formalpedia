-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30550
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:42.061821+00:00
-- url     : https://prove2.me/submissions/e112a048-033f-4ddc-add7-6cd1990d01e6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_a4.hex_83.Thm_OAI_UniversalTensorSquare_sg10392

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,5,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10392

end UniversalTensorSquare
end
end OAI
