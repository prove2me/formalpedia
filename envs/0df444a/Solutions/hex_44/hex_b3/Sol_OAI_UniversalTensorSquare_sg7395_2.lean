-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7395
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:03.248721+00:00
-- url     : https://prove2.me/submissions/fe7c58e0-239e-493d-9c68-b46bbd626eb4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_4f.hex_c8.Thm_OAI_UniversalTensorSquare_sg4358

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,1] [2,1,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg4358

end UniversalTensorSquare
end
end OAI
