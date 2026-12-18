-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.169392+00:00
-- url     : https://prove2.me/submissions/6857b60c-9768-4cc1-889c-62d20f2cbf94

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315
import Theorems.hex_a2.hex_04.Thm_OAI_UniversalTensorSquare_sg3012

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [6,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg315 _root_.OAI.UniversalTensorSquare.sg3012

end UniversalTensorSquare
end
end OAI
