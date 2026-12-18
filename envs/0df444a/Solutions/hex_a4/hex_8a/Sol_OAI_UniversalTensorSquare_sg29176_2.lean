-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29176
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:20.619285+00:00
-- url     : https://prove2.me/submissions/f7d01763-118e-4599-baaf-7eb62d8c86e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_20.hex_e1.Thm_OAI_UniversalTensorSquare_sg21226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,3,3,3,2,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,3,1,1] [4,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg143
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21226

end UniversalTensorSquare
end
end OAI
