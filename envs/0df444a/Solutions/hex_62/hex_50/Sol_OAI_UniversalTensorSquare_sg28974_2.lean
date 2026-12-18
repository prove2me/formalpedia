-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:28.655927+00:00
-- url     : https://prove2.me/submissions/45a07182-cce6-49f4-a9a9-e5d32a340405

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_0f.hex_99.Thm_OAI_UniversalTensorSquare_sg8526
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,4,4,4,4,2,1,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [7,3,3,2,2,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8526
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5420

end UniversalTensorSquare
end
end OAI
