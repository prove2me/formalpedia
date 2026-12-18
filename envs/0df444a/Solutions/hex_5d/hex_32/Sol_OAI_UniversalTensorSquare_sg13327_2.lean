-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13327
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:07.877389+00:00
-- url     : https://prove2.me/submissions/7e5b0461-28c8-44c5-821f-67d521e8af4f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_e1.hex_bf.Thm_OAI_UniversalTensorSquare_sg6872

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [8,6,3,3,2,2,1,1] := by
  have h12 : RowSquare [3,3] [3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6872

end UniversalTensorSquare
end
end OAI
