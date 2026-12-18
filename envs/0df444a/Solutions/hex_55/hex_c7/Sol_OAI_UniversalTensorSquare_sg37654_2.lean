-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37654
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:49.154179+00:00
-- url     : https://prove2.me/submissions/cacb8ea7-6064-4ec9-b4a4-75a9fa221685

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_0e.hex_00.Thm_OAI_UniversalTensorSquare_sg460
import Theorems.hex_cc.hex_53.Thm_OAI_UniversalTensorSquare_sg490

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,9,7,6,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,5,4,3,3,2,2,2,2,2,2,2,1,1] [10,7,7,7,6,6,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg460
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg490

end UniversalTensorSquare
end
end OAI
