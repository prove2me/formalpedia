-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11970
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:25.629103+00:00
-- url     : https://prove2.me/submissions/acb1a57a-2466-48a8-9f04-1d4c0bc26404

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771
import Theorems.hex_4a.hex_22.Thm_OAI_UniversalTensorSquare_sg2050

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,3,3,2,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [5,3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg771
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2050

end UniversalTensorSquare
end
end OAI
