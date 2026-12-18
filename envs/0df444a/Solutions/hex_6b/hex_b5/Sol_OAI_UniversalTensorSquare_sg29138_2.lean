-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:59.454177+00:00
-- url     : https://prove2.me/submissions/d4268f8e-6366-40f4-8e64-24fc87e54334

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_a1.Thm_OAI_UniversalTensorSquare_sg8538
import Theorems.hex_19.hex_07.Thm_OAI_UniversalTensorSquare_sg10130

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,6,6,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8538 _root_.OAI.UniversalTensorSquare.sg10130

end UniversalTensorSquare
end
end OAI
