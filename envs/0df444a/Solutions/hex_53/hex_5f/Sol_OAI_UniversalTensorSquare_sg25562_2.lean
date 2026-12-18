-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25562
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:36.983738+00:00
-- url     : https://prove2.me/submissions/54396ce2-d89e-4b7d-aff0-2eab95fe5757

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_49.hex_88.Thm_OAI_UniversalTensorSquare_sg8350
import Theorems.hex_2b.hex_02.Thm_OAI_UniversalTensorSquare_sg6907

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,4,4,4,3,2] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,3,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg8350
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6907

end UniversalTensorSquare
end
end OAI
