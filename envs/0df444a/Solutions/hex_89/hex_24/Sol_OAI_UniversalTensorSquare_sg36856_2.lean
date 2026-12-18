-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36856
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:03.266252+00:00
-- url     : https://prove2.me/submissions/7ee2af52-8ada-46d1-a3e2-c0d8dbc274fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_49.Thm_OAI_UniversalTensorSquare_sg15636
import Theorems.hex_9e.hex_64.Thm_OAI_UniversalTensorSquare_sg14132
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,5,4,4,4,2,2,2,1,1] := by
  have h12 : RowSquare [12,12,5,5,4,3,2,2,2,2,2,2,2,1,1] [10,9,8,8,5,4,4,4,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15636 _root_.OAI.UniversalTensorSquare.sg14132
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg36

end UniversalTensorSquare
end
end OAI
