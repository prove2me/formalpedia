-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36637
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:14.039287+00:00
-- url     : https://prove2.me/submissions/d92faa09-c874-4c22-ae6d-b7f8bbaab816

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b9.hex_fe.Thm_OAI_UniversalTensorSquare_sg14386
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,5,5,5,4,2,2,2,1,1] := by
  have h12 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [9,7,5,5,4,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14386
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18917

end UniversalTensorSquare
end
end OAI
