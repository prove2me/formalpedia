-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42448
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:02.671854+00:00
-- url     : https://prove2.me/submissions/3c5fc790-bd1f-4263-8fad-1ddf6c8b3e02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7f.hex_0c.Thm_OAI_UniversalTensorSquare_sg20719
import Theorems.hex_5c.hex_ab.Thm_OAI_UniversalTensorSquare_sg16442

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,7,6,6,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20719 _root_.OAI.UniversalTensorSquare.sg16442

end UniversalTensorSquare
end
end OAI
