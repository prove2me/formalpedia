-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29338
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:23.246423+00:00
-- url     : https://prove2.me/submissions/741a8bbe-6dd1-428b-a85a-d1ef0d3afc3b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_4a.hex_a5.Thm_OAI_UniversalTensorSquare_sg21214

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1] [5,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg55 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21214

end UniversalTensorSquare
end
end OAI
