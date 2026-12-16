-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2058
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:36.178914+00:00
-- url     : https://prove2.me/submissions/eb453768-9827-4dd6-9c37-bbb2a98c1820

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bf.hex_1c.Thm_OAI_UniversalTensorSquare_sg181
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg181 _root_.OAI.UniversalTensorSquare.sg89

end UniversalTensorSquare
end
end OAI
