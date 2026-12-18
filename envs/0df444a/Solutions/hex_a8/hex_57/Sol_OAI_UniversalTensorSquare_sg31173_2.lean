-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31173
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:48.684229+00:00
-- url     : https://prove2.me/submissions/bdddf1c3-63a3-446c-947d-2ee1dd8731f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_e0.hex_b3.Thm_OAI_UniversalTensorSquare_sg21125

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,4,2,2,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [4,4,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg55
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21125

end UniversalTensorSquare
end
end OAI
