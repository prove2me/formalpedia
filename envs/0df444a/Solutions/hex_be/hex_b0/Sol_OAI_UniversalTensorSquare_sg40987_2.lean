-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40987
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:52.733808+00:00
-- url     : https://prove2.me/submissions/28fde7d7-3049-4eca-a727-8954d7acce7c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_2b.hex_b3.Thm_OAI_UniversalTensorSquare_sg15849

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,6,6,6,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15849

end UniversalTensorSquare
end
end OAI
