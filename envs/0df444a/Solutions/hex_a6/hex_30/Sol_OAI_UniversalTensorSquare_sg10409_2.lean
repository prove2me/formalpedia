-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10409
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:51.146483+00:00
-- url     : https://prove2.me/submissions/e6f8a3c8-f214-4ba7-8801-0686d8f5348b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,7,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1339 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
