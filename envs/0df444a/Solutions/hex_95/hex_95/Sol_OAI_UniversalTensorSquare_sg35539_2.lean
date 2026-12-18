-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35539
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:24.666762+00:00
-- url     : https://prove2.me/submissions/8a08ccb1-24e1-417c-98c1-a8049457f5c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_13.hex_24.Thm_OAI_UniversalTensorSquare_sg17730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,6,6,6,6,5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17730

end UniversalTensorSquare
end
end OAI
