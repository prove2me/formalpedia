-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20633
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.816374+00:00
-- url     : https://prove2.me/submissions/4c0df7dd-98b6-4d38-a03d-f5c9a3e8afe6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_86.Thm_OAI_UniversalTensorSquare_sg3523
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,8,2,2,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3523 _root_.OAI.UniversalTensorSquare.sg3964

end UniversalTensorSquare
end
end OAI
