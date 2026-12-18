-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26939
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:12.574678+00:00
-- url     : https://prove2.me/submissions/b31a96dd-ca62-42eb-85b6-8531480dea82

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_be.hex_12.Thm_OAI_UniversalTensorSquare_sg9529

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,7,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9529

end UniversalTensorSquare
end
end OAI
