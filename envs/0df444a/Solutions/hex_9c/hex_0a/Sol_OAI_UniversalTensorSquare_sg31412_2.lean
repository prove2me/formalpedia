-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31412
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:05.593491+00:00
-- url     : https://prove2.me/submissions/2fc2643f-bb23-48bf-bc2c-1de025280a94

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_10.hex_f2.Thm_OAI_UniversalTensorSquare_sg5860

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,5,5,2,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [5,3,2,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg8648
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5860

end UniversalTensorSquare
end
end OAI
