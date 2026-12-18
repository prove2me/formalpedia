-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30518
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:40.863496+00:00
-- url     : https://prove2.me/submissions/f23c4418-7baa-4218-9633-055d69c7bb92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_42.hex_78.Thm_OAI_UniversalTensorSquare_sg10398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,4,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10398

end UniversalTensorSquare
end
end OAI
