-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25279
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:42.544095+00:00
-- url     : https://prove2.me/submissions/9fc00aee-09e4-488a-a16f-e538faa8832d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg8867
import Theorems.hex_47.hex_af.Thm_OAI_UniversalTensorSquare_sg9000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8867 _root_.OAI.UniversalTensorSquare.sg9000

end UniversalTensorSquare
end
end OAI
