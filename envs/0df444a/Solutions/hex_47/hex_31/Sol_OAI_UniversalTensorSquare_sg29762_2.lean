-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29762
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:16.525172+00:00
-- url     : https://prove2.me/submissions/e40a3f24-f9a3-4c30-8c02-db6e5d5cac88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877
import Theorems.hex_03.hex_84.Thm_OAI_UniversalTensorSquare_sg15521

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [5,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg877
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15521

end UniversalTensorSquare
end
end OAI
