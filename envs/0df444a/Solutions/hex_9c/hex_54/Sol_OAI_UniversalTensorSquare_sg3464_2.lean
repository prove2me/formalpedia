-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3464
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.681412+00:00
-- url     : https://prove2.me/submissions/499085d1-8120-477a-a4b0-6a500aef9c0b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,1,1,1,1] [5,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [3,2] [3,1,1] 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg808

end UniversalTensorSquare
end
end OAI
