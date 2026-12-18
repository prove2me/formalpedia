-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4735
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:47.362319+00:00
-- url     : https://prove2.me/submissions/203baf3b-d014-4988-8658-5e7308129c4b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_7c.hex_fd.Thm_OAI_UniversalTensorSquare_sg2137

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,3,2,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,1] [2,1,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg2137

end UniversalTensorSquare
end
end OAI
