-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9752
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:29.044518+00:00
-- url     : https://prove2.me/submissions/e7519654-e267-4e7b-917a-9dfbfa25f8c7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg1765
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1765 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
