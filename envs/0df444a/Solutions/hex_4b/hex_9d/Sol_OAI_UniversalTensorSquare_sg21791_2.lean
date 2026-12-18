-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21791
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:10.750088+00:00
-- url     : https://prove2.me/submissions/d0796a87-1a6c-4eeb-a289-865408b754e6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_6c.hex_42.Thm_OAI_UniversalTensorSquare_sg6154
import Theorems.hex_a4.hex_52.Thm_OAI_UniversalTensorSquare_sg6230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,5,4,2,2,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [4,3,3,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg6154
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6230

end UniversalTensorSquare
end
end OAI
