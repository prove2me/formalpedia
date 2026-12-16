-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:11.637116+00:00
-- url     : https://prove2.me/submissions/2fc36902-0703-49ff-b7aa-489210a86b6c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1,1,1,1] [6,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20 _root_.OAI.UniversalTensorSquare.sg17

end UniversalTensorSquare
end
end OAI
