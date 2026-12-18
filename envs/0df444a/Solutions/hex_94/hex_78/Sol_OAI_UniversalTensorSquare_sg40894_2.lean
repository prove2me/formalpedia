-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40894
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:06.029405+00:00
-- url     : https://prove2.me/submissions/aec44a30-7610-4668-be16-ce8a23482af4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_f2.hex_58.Thm_OAI_UniversalTensorSquare_sg12418
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,7,6,6,3,2,2,2,2,2,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [9,8,4,3,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg12418
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20633

end UniversalTensorSquare
end
end OAI
