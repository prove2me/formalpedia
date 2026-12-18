-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33032
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.298084+00:00
-- url     : https://prove2.me/submissions/7d646c79-740d-48d8-9684-d55a3e2595fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_86.hex_94.Thm_OAI_UniversalTensorSquare_sg16266

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,8,5,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16266

end UniversalTensorSquare
end
end OAI
