-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28950
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:42.450615+00:00
-- url     : https://prove2.me/submissions/29d4a604-7489-4484-8a2d-40cdd8008c55

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_e0.hex_40.Thm_OAI_UniversalTensorSquare_sg9250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,4,4,3,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9250

end UniversalTensorSquare
end
end OAI
