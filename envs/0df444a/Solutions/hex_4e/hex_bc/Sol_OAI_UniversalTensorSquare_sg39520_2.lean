-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39520
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:51.802038+00:00
-- url     : https://prove2.me/submissions/58855be2-6c3a-4f15-9120-8185312b35f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633
import Theorems.hex_0e.hex_f2.Thm_OAI_UniversalTensorSquare_sg13708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,8,4,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,6,3,3,3,3,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg20633
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13708

end UniversalTensorSquare
end
end OAI
