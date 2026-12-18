-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.782079+00:00
-- url     : https://prove2.me/submissions/9392243c-b64b-43f7-995a-f674c34a13c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_60.hex_0b.Thm_OAI_UniversalTensorSquare_sg435
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,4,3,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [8,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg435 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
