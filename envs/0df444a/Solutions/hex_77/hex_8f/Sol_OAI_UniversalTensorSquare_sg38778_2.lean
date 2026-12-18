-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38778
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:50.323476+00:00
-- url     : https://prove2.me/submissions/26a59e73-26d0-46bd-9c0c-ebf3199a5fe9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_80.hex_a1.Thm_OAI_UniversalTensorSquare_sg20006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,4,4,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18914 _root_.OAI.UniversalTensorSquare.sg20006

end UniversalTensorSquare
end
end OAI
