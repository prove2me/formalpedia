-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31030
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:36.540088+00:00
-- url     : https://prove2.me/submissions/6acc041a-4cf3-4d6f-ad67-59dc0816e6e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_0f.hex_bf.Thm_OAI_UniversalTensorSquare_sg7000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,4,3,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg7000

end UniversalTensorSquare
end
end OAI
