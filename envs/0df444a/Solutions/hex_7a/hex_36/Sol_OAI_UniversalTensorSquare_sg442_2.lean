-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg442
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:38.595798+00:00
-- url     : https://prove2.me/submissions/a15abe0f-b784-4f4f-8226-da2a830a0660

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,2,1,1,1] [5,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg42

end UniversalTensorSquare
end
end OAI
