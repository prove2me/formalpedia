-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24328
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:23.632462+00:00
-- url     : https://prove2.me/submissions/5d5c2ae3-f2a1-4bd2-a3b1-a0f8b6d80ded

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_26.hex_ea.Thm_OAI_UniversalTensorSquare_sg5422
import Theorems.hex_fa.hex_70.Thm_OAI_UniversalTensorSquare_sg9267

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,4,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,3,3,3,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5422
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9267

end UniversalTensorSquare
end
end OAI
