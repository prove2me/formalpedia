-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:00.917678+00:00
-- url     : https://prove2.me/submissions/7381f39b-6ff1-46f2-b53b-a71e904a0edb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_34.hex_2e.Thm_OAI_UniversalTensorSquare_sg5436
import Theorems.hex_b8.hex_73.Thm_OAI_UniversalTensorSquare_sg9325

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,4,4,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [8,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5436
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9325

end UniversalTensorSquare
end
end OAI
