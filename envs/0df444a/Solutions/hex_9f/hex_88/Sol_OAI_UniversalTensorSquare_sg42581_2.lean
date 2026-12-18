-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42581
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:03.958042+00:00
-- url     : https://prove2.me/submissions/0e7a639e-e50f-4f75-81a6-2999ea35ad1c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_d1.hex_15.Thm_OAI_UniversalTensorSquare_sg20149

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,7,6,6,4,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg20149

end UniversalTensorSquare
end
end OAI
