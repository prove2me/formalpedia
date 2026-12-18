-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30400
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:27.072985+00:00
-- url     : https://prove2.me/submissions/ebb0c4d7-f1ce-4075-9d85-d87982a96b5a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_51.hex_cc.Thm_OAI_UniversalTensorSquare_sg9792

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,5,3,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9792

end UniversalTensorSquare
end
end OAI
