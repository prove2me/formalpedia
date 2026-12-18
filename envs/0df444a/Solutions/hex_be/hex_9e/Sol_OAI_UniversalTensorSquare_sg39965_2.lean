-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39965
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:09.414641+00:00
-- url     : https://prove2.me/submissions/ac598b2c-aef7-478a-a4e1-bdd9a423b6d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_6b.hex_be.Thm_OAI_UniversalTensorSquare_sg17523

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,7,5,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17523

end UniversalTensorSquare
end
end OAI
