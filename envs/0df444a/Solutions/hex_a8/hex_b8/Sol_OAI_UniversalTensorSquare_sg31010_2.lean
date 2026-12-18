-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:36.484103+00:00
-- url     : https://prove2.me/submissions/1e430648-7427-4e90-b1c4-ee2c342a66d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_c8.hex_61.Thm_OAI_UniversalTensorSquare_sg10500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,3,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10500

end UniversalTensorSquare
end
end OAI
