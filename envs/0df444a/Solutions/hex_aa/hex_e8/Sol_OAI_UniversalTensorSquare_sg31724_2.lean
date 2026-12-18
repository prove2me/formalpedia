-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31724
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:06.947824+00:00
-- url     : https://prove2.me/submissions/0a86e2a2-7dd5-48bf-9d22-f7071e6ddd81

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_6b.hex_37.Thm_OAI_UniversalTensorSquare_sg5854

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [12,8,5,4,3,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [6,5,3,2,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg8660
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5854

end UniversalTensorSquare
end
end OAI
