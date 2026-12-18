-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7269
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:49.241733+00:00
-- url     : https://prove2.me/submissions/f314d85c-a77f-40d4-a42a-f9b8a443f61a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_d0.hex_db.Thm_OAI_UniversalTensorSquare_sg3998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,2,2,1,1] [5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg3998

end UniversalTensorSquare
end
end OAI
