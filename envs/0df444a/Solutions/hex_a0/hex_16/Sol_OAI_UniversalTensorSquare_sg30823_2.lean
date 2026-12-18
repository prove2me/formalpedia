-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30823
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:41.777887+00:00
-- url     : https://prove2.me/submissions/888e14c9-1ff5-44cb-8c85-a811cec27de0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_06.hex_05.Thm_OAI_UniversalTensorSquare_sg5024

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,3,3,3,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,7,2,1,1,1,1,1,1,1] [8,2,2,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg8798
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5024

end UniversalTensorSquare
end
end OAI
