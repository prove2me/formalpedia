-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26982
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:17.920488+00:00
-- url     : https://prove2.me/submissions/37c17204-42ad-41eb-8bb3-dc149992da06

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_1a.Thm_OAI_UniversalTensorSquare_sg960
import Theorems.hex_c2.hex_a4.Thm_OAI_UniversalTensorSquare_sg21132

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg960 _root_.OAI.UniversalTensorSquare.sg21132

end UniversalTensorSquare
end
end OAI
