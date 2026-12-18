-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28847
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:37.34114+00:00
-- url     : https://prove2.me/submissions/c998899a-6aab-45c3-84d5-7804ed7107ef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_2e.hex_fb.Thm_OAI_UniversalTensorSquare_sg10408

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,5,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10408

end UniversalTensorSquare
end
end OAI
