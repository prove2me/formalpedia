-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:56.931299+00:00
-- url     : https://prove2.me/submissions/f752d087-e73c-435a-b5f9-244d0b522b7a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_e8.hex_6f.Thm_OAI_UniversalTensorSquare_sg17843

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,7,5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17843

end UniversalTensorSquare
end
end OAI
