-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:37.380528+00:00
-- url     : https://prove2.me/submissions/0fcfad22-26ca-4c2d-8eec-fc88249c4218

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a2.hex_2a.Thm_OAI_UniversalTensorSquare_sg3501
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,3,2,2,1,1,1,1,1,1,1] [3,3,3,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3501 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
