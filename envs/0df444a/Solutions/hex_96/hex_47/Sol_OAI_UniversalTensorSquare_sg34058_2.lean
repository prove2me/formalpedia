-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34058
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:37.177505+00:00
-- url     : https://prove2.me/submissions/a70a82c8-75a3-48f4-b738-014cb63780b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_89.Thm_OAI_UniversalTensorSquare_sg20515
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,7,7,5,4,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20515 _root_.OAI.UniversalTensorSquare.sg17300

end UniversalTensorSquare
end
end OAI
