-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31786
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:08.373629+00:00
-- url     : https://prove2.me/submissions/4f7d6217-12bc-4137-8a1a-5a7f2435c0f1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_b3.Thm_OAI_UniversalTensorSquare_sg8501
import Theorems.hex_36.hex_c1.Thm_OAI_UniversalTensorSquare_sg10315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,10,4,4,4,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8501 _root_.OAI.UniversalTensorSquare.sg10315

end UniversalTensorSquare
end
end OAI
