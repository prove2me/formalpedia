-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43047
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:21.161535+00:00
-- url     : https://prove2.me/submissions/32566970-2ac3-4ffa-a903-61299923c42e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_85.hex_b9.Thm_OAI_UniversalTensorSquare_sg13990

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,7,6,6,5,4,3,3,1,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,3,2,2,2,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20510
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13990

end UniversalTensorSquare
end
end OAI
