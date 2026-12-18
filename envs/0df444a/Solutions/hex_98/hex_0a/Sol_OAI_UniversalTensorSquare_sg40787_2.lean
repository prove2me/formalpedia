-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40787
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:49.291122+00:00
-- url     : https://prove2.me/submissions/c7c5f4d3-c615-4209-8e8d-fc8a9b993487

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_7b.hex_a0.Thm_OAI_UniversalTensorSquare_sg20423
import Theorems.hex_1e.hex_44.Thm_OAI_UniversalTensorSquare_sg13818

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,6,5,5,5,5,5,3,2,2,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,6,4,3,3,3,2,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg20423
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13818

end UniversalTensorSquare
end
end OAI
