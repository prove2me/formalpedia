-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport13_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:37.337684+00:00
-- url     : https://prove2.me/submissions/7c41cf2e-07cd-4cd6-a957-2bcfde73c843

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_35.hex_7f.Thm_OAI_UniversalTensorSquare_sg796

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2] [5,5,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg796

end UniversalTensorSquare
end
end OAI
