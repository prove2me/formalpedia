-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23821
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:33.959382+00:00
-- url     : https://prove2.me/submissions/c29489c3-3cb2-425d-aa4c-a1b255f19fa1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_c6.Thm_OAI_UniversalTensorSquare_sg8345
import Theorems.hex_07.hex_fa.Thm_OAI_UniversalTensorSquare_sg10625

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8345 _root_.OAI.UniversalTensorSquare.sg10625

end UniversalTensorSquare
end
end OAI
