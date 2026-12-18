-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25655
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:35.834581+00:00
-- url     : https://prove2.me/submissions/c6d1ec4d-bd3e-46e7-beb7-b935071b05f7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_d8.hex_48.Thm_OAI_UniversalTensorSquare_sg21325

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,6,5,2,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [3,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg143
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21325

end UniversalTensorSquare
end
end OAI
