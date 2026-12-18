-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19645
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:46.961195+00:00
-- url     : https://prove2.me/submissions/f861082c-b16f-4f23-984f-d7ada793d78b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_94.hex_50.Thm_OAI_UniversalTensorSquare_sg12720
import Theorems.hex_07.hex_57.Thm_OAI_UniversalTensorSquare_sg97

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,7,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12720 _root_.OAI.UniversalTensorSquare.sg97

end UniversalTensorSquare
end
end OAI
