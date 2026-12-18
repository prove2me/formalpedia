-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42383
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:10.822203+00:00
-- url     : https://prove2.me/submissions/ca9d6e29-087f-4b55-9f6f-624c54debf31

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768
import Theorems.hex_94.hex_95.Thm_OAI_UniversalTensorSquare_sg12573

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,9,6,5,4,4,4,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,6,6,4,3,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg768
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12573

end UniversalTensorSquare
end
end OAI
