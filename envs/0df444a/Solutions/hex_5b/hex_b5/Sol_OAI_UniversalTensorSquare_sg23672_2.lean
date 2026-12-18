-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23672
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.13227+00:00
-- url     : https://prove2.me/submissions/9a0ff433-53f6-43af-9ea5-c2758510a625

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_fa.hex_6d.Thm_OAI_UniversalTensorSquare_sg23533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1,1] [7,5,5,5,5,5,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg23533

end UniversalTensorSquare
end
end OAI
