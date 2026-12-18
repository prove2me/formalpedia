-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27516
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:41.753821+00:00
-- url     : https://prove2.me/submissions/0ed30e9d-1b53-471e-b8c2-2b4fc0d91e39

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_9e.hex_3e.Thm_OAI_UniversalTensorSquare_sg10403

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,7,5,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10403

end UniversalTensorSquare
end
end OAI
