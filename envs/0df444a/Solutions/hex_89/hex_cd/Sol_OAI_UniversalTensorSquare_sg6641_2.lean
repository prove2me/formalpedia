-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6641
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:32.628533+00:00
-- url     : https://prove2.me/submissions/8c762679-8806-40fd-97ca-db7799fdc18b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_9f.Thm_OAI_UniversalTensorSquare_sg942
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [4,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg942 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
