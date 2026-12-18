-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17875
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.009881+00:00
-- url     : https://prove2.me/submissions/23820eb8-f7ea-413b-88e5-a42cf954e782

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_0e.hex_f2.Thm_OAI_UniversalTensorSquare_sg13708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [10,5,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg13708

end UniversalTensorSquare
end
end OAI
