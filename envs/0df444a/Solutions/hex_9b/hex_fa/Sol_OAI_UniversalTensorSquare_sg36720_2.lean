-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36720
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:24.1411+00:00
-- url     : https://prove2.me/submissions/84bca0de-5a6e-4001-9c66-ef506138692e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_38.hex_3f.Thm_OAI_UniversalTensorSquare_sg18953

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,7,5,5,5,5,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg18953

end UniversalTensorSquare
end
end OAI
