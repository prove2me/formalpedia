-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34375
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:53.267524+00:00
-- url     : https://prove2.me/submissions/8c508613-4557-4ac8-b82f-07e2fbfb8d7e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_5e.hex_1c.Thm_OAI_UniversalTensorSquare_sg458
import Theorems.hex_cc.hex_53.Thm_OAI_UniversalTensorSquare_sg490

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,6,5,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,5,4,3,3,2,2,2,2,2,2,2,1,1] [9,9,8,7,5,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg458
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg490

end UniversalTensorSquare
end
end OAI
