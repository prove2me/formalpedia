-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39867
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:54.652046+00:00
-- url     : https://prove2.me/submissions/00f1755b-33c9-4ea0-8956-a15d084d6406

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713
import Theorems.hex_47.hex_4b.Thm_OAI_UniversalTensorSquare_sg16333

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,8,8,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20713 _root_.OAI.UniversalTensorSquare.sg16333

end UniversalTensorSquare
end
end OAI
