-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:59.618072+00:00
-- url     : https://prove2.me/submissions/fee8a32f-a7ef-4ca2-9d29-472e2e919f2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_55.hex_7c.Thm_OAI_UniversalTensorSquare_sg6650

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,5,5,4,4,4,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1] [4,3,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3964 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6650

end UniversalTensorSquare
end
end OAI
