-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31772
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:08.248008+00:00
-- url     : https://prove2.me/submissions/552a9694-75d0-4b6c-80ff-283a0b8a734c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_b3.Thm_OAI_UniversalTensorSquare_sg8501
import Theorems.hex_bf.hex_4b.Thm_OAI_UniversalTensorSquare_sg10298

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,9,4,4,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8501 _root_.OAI.UniversalTensorSquare.sg10298

end UniversalTensorSquare
end
end OAI
