-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24780
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:04.289571+00:00
-- url     : https://prove2.me/submissions/44e035b1-effe-4f96-8f31-362b2a6d5ca8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276
import Theorems.hex_b5.hex_3d.Thm_OAI_UniversalTensorSquare_sg9788

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,3,3,3,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [9,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5276
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9788

end UniversalTensorSquare
end
end OAI
