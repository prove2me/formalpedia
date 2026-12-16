-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4987
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.62816+00:00
-- url     : https://prove2.me/submissions/5caf9e90-7c6b-4d6a-adc3-bd3c4385b865

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_d0.Thm_OAI_UniversalTensorSquare_sg356
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,4,2,1,1] [4,4,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg356 _root_.OAI.UniversalTensorSquare.sg588

end UniversalTensorSquare
end
end OAI
