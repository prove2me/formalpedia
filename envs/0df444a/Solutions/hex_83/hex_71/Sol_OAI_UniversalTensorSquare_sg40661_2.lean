-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40661
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:37.101744+00:00
-- url     : https://prove2.me/submissions/57129282-a26b-4455-abe4-8113341d7985

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_fc.hex_8a.Thm_OAI_UniversalTensorSquare_sg17839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,8,5,5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17839

end UniversalTensorSquare
end
end OAI
