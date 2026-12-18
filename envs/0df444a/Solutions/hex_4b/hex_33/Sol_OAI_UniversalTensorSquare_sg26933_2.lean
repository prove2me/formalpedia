-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26933
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:57.463948+00:00
-- url     : https://prove2.me/submissions/e935be83-61b9-4c50-9ee5-d462394a3ca3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_1c.hex_e4.Thm_OAI_UniversalTensorSquare_sg10288

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,7,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10288

end UniversalTensorSquare
end
end OAI
