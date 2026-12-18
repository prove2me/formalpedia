-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6471
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:36.843221+00:00
-- url     : https://prove2.me/submissions/2fb6ce68-6957-46a5-a078-0daec4ba3ca8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_77.hex_9b.Thm_OAI_UniversalTensorSquare_sg748

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,2,1,1,1] [2,2,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,2,2,1] [5,4] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg23
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg748

end UniversalTensorSquare
end
end OAI
