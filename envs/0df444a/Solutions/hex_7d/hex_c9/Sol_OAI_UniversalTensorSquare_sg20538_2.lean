-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20538
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.730073+00:00
-- url     : https://prove2.me/submissions/80804102-a84b-4d85-9009-ca1cbb5412cb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_14.hex_07.Thm_OAI_UniversalTensorSquare_sg1188
import Theorems.hex_3b.hex_5d.Thm_OAI_UniversalTensorSquare_sg8000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [5,5,3,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1188 _root_.OAI.UniversalTensorSquare.sg8000

end UniversalTensorSquare
end
end OAI
