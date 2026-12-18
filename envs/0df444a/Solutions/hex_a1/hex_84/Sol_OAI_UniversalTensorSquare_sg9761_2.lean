-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9761
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:29.796824+00:00
-- url     : https://prove2.me/submissions/a386ddfc-7a5f-4bdb-9099-aa5be06700bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_06.hex_ea.Thm_OAI_UniversalTensorSquare_sg1767
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,5,4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1767 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
