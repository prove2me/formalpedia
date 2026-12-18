-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40943
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:52.429053+00:00
-- url     : https://prove2.me/submissions/4b135b94-edd1-446a-bab3-7da7d171274f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_66.hex_9b.Thm_OAI_UniversalTensorSquare_sg17362

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,7,7,7,5,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17362

end UniversalTensorSquare
end
end OAI
