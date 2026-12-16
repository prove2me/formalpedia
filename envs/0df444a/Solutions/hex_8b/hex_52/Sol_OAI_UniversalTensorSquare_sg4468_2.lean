-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4468
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:25.020484+00:00
-- url     : https://prove2.me/submissions/3535de0b-8b46-4a3e-9c1b-92afe00cd5ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_57.Thm_OAI_UniversalTensorSquare_sg97
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,1,1,1,1] [4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg97 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
