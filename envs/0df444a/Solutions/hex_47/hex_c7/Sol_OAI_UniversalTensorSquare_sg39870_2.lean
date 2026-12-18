-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39870
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:54.659589+00:00
-- url     : https://prove2.me/submissions/b4a6ab52-6293-462d-bbf8-bfb919d323fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_49.hex_9f.Thm_OAI_UniversalTensorSquare_sg17268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,8,8,5,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17268

end UniversalTensorSquare
end
end OAI
