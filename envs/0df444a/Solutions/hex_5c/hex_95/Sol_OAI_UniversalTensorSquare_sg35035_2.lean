-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:49.048594+00:00
-- url     : https://prove2.me/submissions/62adb2c5-c2b6-4162-933a-41a6510a3e53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_fa.hex_85.Thm_OAI_UniversalTensorSquare_sg17329

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,6,4,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17329

end UniversalTensorSquare
end
end OAI
