-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30847
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:57.592353+00:00
-- url     : https://prove2.me/submissions/c4d5a9e0-7df0-4bdd-a86e-1d7a8a2506ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_13.hex_ed.Thm_OAI_UniversalTensorSquare_sg8400
import Theorems.hex_41.hex_2c.Thm_OAI_UniversalTensorSquare_sg8525

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,4,3,3,3,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [7,6,2,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg8400
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8525

end UniversalTensorSquare
end
end OAI
