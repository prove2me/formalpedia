-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16266
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:11.976856+00:00
-- url     : https://prove2.me/submissions/a66fa91f-dd65-46a5-83d6-d27e5ab07535

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_b0.Thm_OAI_UniversalTensorSquare_sg3556
import Theorems.hex_88.hex_3e.Thm_OAI_UniversalTensorSquare_sg4320

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3556 _root_.OAI.UniversalTensorSquare.sg4320

end UniversalTensorSquare
end
end OAI
