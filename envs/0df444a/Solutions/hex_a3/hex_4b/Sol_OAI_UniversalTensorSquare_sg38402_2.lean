-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38402
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:40.680046+00:00
-- url     : https://prove2.me/submissions/ebb7c1d9-2818-49a5-acf4-32c4d8c3a622

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_e2.hex_f6.Thm_OAI_UniversalTensorSquare_sg16348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,4,4,4,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16348

end UniversalTensorSquare
end
end OAI
