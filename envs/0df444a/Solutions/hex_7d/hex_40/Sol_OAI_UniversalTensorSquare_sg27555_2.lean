-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27555
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:43.437054+00:00
-- url     : https://prove2.me/submissions/64cf4207-96ea-4561-96a1-4f7fbd2edf6c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_9a.hex_fa.Thm_OAI_UniversalTensorSquare_sg10291

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,5,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10291

end UniversalTensorSquare
end
end OAI
