-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30901
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:28.850678+00:00
-- url     : https://prove2.me/submissions/44c96eb2-01cc-4e6d-9834-6fd5b337d6c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_00.Thm_OAI_UniversalTensorSquare_sg11468
import Theorems.hex_9d.hex_01.Thm_OAI_UniversalTensorSquare_sg6997

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,5,4,2,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11468 _root_.OAI.UniversalTensorSquare.sg6997

end UniversalTensorSquare
end
end OAI
