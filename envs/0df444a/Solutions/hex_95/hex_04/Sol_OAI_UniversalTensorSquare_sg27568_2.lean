-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27568
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:44.118925+00:00
-- url     : https://prove2.me/submissions/ceecc18e-df19-4c31-877f-b46bc55936be

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_01.hex_36.Thm_OAI_UniversalTensorSquare_sg9085

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,8,6,5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8861 _root_.OAI.UniversalTensorSquare.sg9085

end UniversalTensorSquare
end
end OAI
