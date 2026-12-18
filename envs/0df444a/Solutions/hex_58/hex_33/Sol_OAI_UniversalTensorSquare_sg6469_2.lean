-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6469
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:36.15332+00:00
-- url     : https://prove2.me/submissions/b6ff9e9d-2c31-4452-97b9-8d3b4c657b07

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6a.hex_8f.Thm_OAI_UniversalTensorSquare_sg727
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,2,1,1,1,1] [9,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg727 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg71

end UniversalTensorSquare
end
end OAI
