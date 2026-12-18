-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34076
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:37.683212+00:00
-- url     : https://prove2.me/submissions/1dd9f06c-a959-4d16-aacd-a2a9ee15cb20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_44.Thm_OAI_UniversalTensorSquare_sg20819
import Theorems.hex_9f.hex_57.Thm_OAI_UniversalTensorSquare_sg16148

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,7,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20819 _root_.OAI.UniversalTensorSquare.sg16148

end UniversalTensorSquare
end
end OAI
