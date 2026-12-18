-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16667
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:12.199568+00:00
-- url     : https://prove2.me/submissions/ca52381c-0f48-432f-ac7d-e4868f17b2f9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d0.hex_52.Thm_OAI_UniversalTensorSquare_sg3691
import Theorems.hex_b9.hex_0b.Thm_OAI_UniversalTensorSquare_sg4075

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3691 _root_.OAI.UniversalTensorSquare.sg4075

end UniversalTensorSquare
end
end OAI
