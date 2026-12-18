-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42952
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:22.707978+00:00
-- url     : https://prove2.me/submissions/4655941c-dd96-4dc5-a3d7-290f8b31a969

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_97.Thm_OAI_UniversalTensorSquare_sg2596
import Theorems.hex_83.hex_0b.Thm_OAI_UniversalTensorSquare_sg8178
import Theorems.hex_08.hex_68.Thm_OAI_UniversalTensorSquare_sg14134

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,8,7,5,5,4,4,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,4,3,2,1,1,1,1,1,1,1,1] [8,3,3,3,3,3,3,3,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2596 _root_.OAI.UniversalTensorSquare.sg8178
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14134

end UniversalTensorSquare
end
end OAI
