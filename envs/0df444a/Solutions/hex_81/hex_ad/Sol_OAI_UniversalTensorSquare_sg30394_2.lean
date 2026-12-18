-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30394
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:26.886233+00:00
-- url     : https://prove2.me/submissions/c1dede1f-6a59-4dcd-9f0b-7c6590449b2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_83.hex_0e.Thm_OAI_UniversalTensorSquare_sg10488

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,5,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10488

end UniversalTensorSquare
end
end OAI
