-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35496
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:15.091303+00:00
-- url     : https://prove2.me/submissions/53eb7d19-5728-4dcb-bbd9-df2025899f0d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_00.hex_84.Thm_OAI_UniversalTensorSquare_sg17405

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,6,5,5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20533 _root_.OAI.UniversalTensorSquare.sg17405

end UniversalTensorSquare
end
end OAI
