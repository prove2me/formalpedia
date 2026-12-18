-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39249
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:49.685531+00:00
-- url     : https://prove2.me/submissions/a65b097f-78d1-4617-a504-3ada73fdad4e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_cc.Thm_OAI_UniversalTensorSquare_sg11748
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151
import Theorems.hex_9f.hex_57.Thm_OAI_UniversalTensorSquare_sg16148

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,6,3,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,8,2,2,1,1,1,1,1,1,1,1,1] [6,5,2,2,2,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11748 _root_.OAI.UniversalTensorSquare.sg151
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg16148

end UniversalTensorSquare
end
end OAI
