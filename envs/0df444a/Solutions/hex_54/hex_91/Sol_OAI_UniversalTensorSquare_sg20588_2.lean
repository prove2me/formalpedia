-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20588
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:19.967523+00:00
-- url     : https://prove2.me/submissions/77c26d77-1214-44c4-8388-c68a337af537

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_5e.hex_14.Thm_OAI_UniversalTensorSquare_sg1169
import Theorems.hex_e8.hex_1b.Thm_OAI_UniversalTensorSquare_sg6151

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,4,3,2,2,2,1,1] [9,9,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [7,5] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1169
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6151

end UniversalTensorSquare
end
end OAI
