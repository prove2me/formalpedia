-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25745
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:54.509741+00:00
-- url     : https://prove2.me/submissions/de36ac16-7a97-4384-b0df-670dfc90e6c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_2c.Thm_OAI_UniversalTensorSquare_sg8525
import Theorems.hex_fe.hex_36.Thm_OAI_UniversalTensorSquare_sg10131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,3,3,3,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8525 _root_.OAI.UniversalTensorSquare.sg10131

end UniversalTensorSquare
end
end OAI
