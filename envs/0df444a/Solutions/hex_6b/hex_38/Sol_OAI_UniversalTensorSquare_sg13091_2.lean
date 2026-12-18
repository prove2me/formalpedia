-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:02.317332+00:00
-- url     : https://prove2.me/submissions/c80c5f61-4f2d-40f2-94fe-3ed021141897

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_8a.hex_6f.Thm_OAI_UniversalTensorSquare_sg236
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,5,4,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
