-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6468
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:36.21108+00:00
-- url     : https://prove2.me/submissions/7c9824b7-e72c-482c-af8a-524e33430e7e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_8c.Thm_OAI_UniversalTensorSquare_sg728
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,2,1,1,1,1] [10,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg728 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg71

end UniversalTensorSquare
end
end OAI
