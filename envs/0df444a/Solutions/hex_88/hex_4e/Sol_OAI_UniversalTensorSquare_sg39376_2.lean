-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39376
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:50.496847+00:00
-- url     : https://prove2.me/submissions/8e762429-9223-4dd8-9dc6-820f8d17df16

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_15.hex_b2.Thm_OAI_UniversalTensorSquare_sg12367
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,7,7,6,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,5,4,4,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg12367
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20633

end UniversalTensorSquare
end
end OAI
