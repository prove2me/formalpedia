-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12125
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:36.9847+00:00
-- url     : https://prove2.me/submissions/00b3d9e4-6b05-423b-b602-080b4f902fd0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_22.hex_59.Thm_OAI_UniversalTensorSquare_sg265
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [7,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg265
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
