-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27832
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:00.124152+00:00
-- url     : https://prove2.me/submissions/d8cf95ee-1e39-4d46-b99a-0451f2d135b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c7.hex_26.Thm_OAI_UniversalTensorSquare_sg561
import Theorems.hex_04.hex_ad.Thm_OAI_UniversalTensorSquare_sg21128

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,4,4,4,3,3,3,3,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [3,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg561
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21128

end UniversalTensorSquare
end
end OAI
