-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26896
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:38.972658+00:00
-- url     : https://prove2.me/submissions/e1d59f80-bfac-4d55-8357-7be9daba99cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_08.Thm_OAI_UniversalTensorSquare_sg8489
import Theorems.hex_4e.hex_5e.Thm_OAI_UniversalTensorSquare_sg10182

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,5,5,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8489 _root_.OAI.UniversalTensorSquare.sg10182

end UniversalTensorSquare
end
end OAI
