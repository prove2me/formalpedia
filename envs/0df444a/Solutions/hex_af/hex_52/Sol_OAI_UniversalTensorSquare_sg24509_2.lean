-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24509
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:04.863495+00:00
-- url     : https://prove2.me/submissions/b06d02dd-2c75-4e4b-8566-2eef6277126b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_9a.hex_4d.Thm_OAI_UniversalTensorSquare_sg9850

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,4,3,3,3,3,2,2,2] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [5,5,5,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9850

end UniversalTensorSquare
end
end OAI
