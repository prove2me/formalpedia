-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43097
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:23.150618+00:00
-- url     : https://prove2.me/submissions/0547f4d5-6830-4757-9d7f-f7b5edc66081

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_97.Thm_OAI_UniversalTensorSquare_sg2596
import Theorems.hex_83.hex_0b.Thm_OAI_UniversalTensorSquare_sg8178
import Theorems.hex_fa.hex_0e.Thm_OAI_UniversalTensorSquare_sg14130

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,6,6,4,4,4,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,4,3,2,1,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,3,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2596 _root_.OAI.UniversalTensorSquare.sg8178
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14130

end UniversalTensorSquare
end
end OAI
