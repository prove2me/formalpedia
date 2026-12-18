-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:30.59104+00:00
-- url     : https://prove2.me/submissions/e87d8f5b-ea87-4f9f-a42e-006a7d8e9f0b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_f0.hex_8e.Thm_OAI_UniversalTensorSquare_sg17714

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,7,7,7,6,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17714

end UniversalTensorSquare
end
end OAI
