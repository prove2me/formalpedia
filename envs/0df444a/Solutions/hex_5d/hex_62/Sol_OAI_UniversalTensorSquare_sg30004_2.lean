-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:58.039935+00:00
-- url     : https://prove2.me/submissions/acec24b1-0d9e-4fdb-ac8c-73fa5778ab38

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_bf.hex_35.Thm_OAI_UniversalTensorSquare_sg5261
import Theorems.hex_8c.hex_dd.Thm_OAI_UniversalTensorSquare_sg9909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,3,3,3,3,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [8,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5261
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9909

end UniversalTensorSquare
end
end OAI
