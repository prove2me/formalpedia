-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:28.784785+00:00
-- url     : https://prove2.me/submissions/fac66107-63a4-43b7-9d56-fdeabacd6603

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17300

end UniversalTensorSquare
end
end OAI
