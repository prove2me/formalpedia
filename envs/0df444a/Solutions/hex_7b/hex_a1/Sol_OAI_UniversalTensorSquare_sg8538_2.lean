-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8538
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:47.062931+00:00
-- url     : https://prove2.me/submissions/5dd910aa-b147-4c9e-98b1-1f8cd8ac3311

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000
import Theorems.hex_87.hex_27.Thm_OAI_UniversalTensorSquare_sg1328

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [4,3,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1000 _root_.OAI.UniversalTensorSquare.sg1328

end UniversalTensorSquare
end
end OAI
