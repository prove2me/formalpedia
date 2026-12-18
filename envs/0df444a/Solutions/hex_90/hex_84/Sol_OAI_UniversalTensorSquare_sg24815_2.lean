-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24815
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:08.265246+00:00
-- url     : https://prove2.me/submissions/73c1ba2a-ad7b-4a01-af25-4564e64fd7f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,4,3,3,2,2,2,2,2] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,5,4,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5236 _root_.OAI.UniversalTensorSquare.sg34
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6994

end UniversalTensorSquare
end
end OAI
