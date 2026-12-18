-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37715
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:29:11.337415+00:00
-- url     : https://prove2.me/submissions/38f3b62c-1f4c-4cd3-8230-5cf883da1465

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_1e.hex_44.Thm_OAI_UniversalTensorSquare_sg13818

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,5,5,5,5,5,5,4,2,2,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,6,4,4,3,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20535
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13818

end UniversalTensorSquare
end
end OAI
