-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26508
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:13.41613+00:00
-- url     : https://prove2.me/submissions/df995efb-70ab-4d99-a4f6-b8f0d1e2614d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_b6.hex_9a.Thm_OAI_UniversalTensorSquare_sg10243

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,4,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10243

end UniversalTensorSquare
end
end OAI
