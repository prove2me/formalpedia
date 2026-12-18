-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27291
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:15.654632+00:00
-- url     : https://prove2.me/submissions/86d97d14-9a44-4e69-a99e-993697fc66b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,5,4,4,3,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1,1,1] [8,4,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg6735
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6398

end UniversalTensorSquare
end
end OAI
