-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1812
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:56.31355+00:00
-- url     : https://prove2.me/submissions/85096fc2-bbba-42b2-9360-5cd0f498cd53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_c7.hex_26.Thm_OAI_UniversalTensorSquare_sg561

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1] [3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg561

end UniversalTensorSquare
end
end OAI
