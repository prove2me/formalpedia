-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:41.571605+00:00
-- url     : https://prove2.me/submissions/ddaee936-a807-4bec-94c4-8ab3add73a03

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_ae.Thm_OAI_UniversalTensorSquare_sg1947
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,1,1,1,1,1,1,1,1,1,1] [6,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1947 _root_.OAI.UniversalTensorSquare.sg179

end UniversalTensorSquare
end
end OAI
