-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30608
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:04.902287+00:00
-- url     : https://prove2.me/submissions/15c0e1ca-2d42-46fe-9773-0627de5ff7c1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_ad.hex_a0.Thm_OAI_UniversalTensorSquare_sg8221
import Theorems.hex_af.hex_1e.Thm_OAI_UniversalTensorSquare_sg1812

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,8,3,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,3,2,2,2,2,2,2,2,1,1] [14,3,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg718 _root_.OAI.UniversalTensorSquare.sg8221
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg1812

end UniversalTensorSquare
end
end OAI
