-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38680
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:37.106747+00:00
-- url     : https://prove2.me/submissions/9ad3426f-ec5b-494a-9c9b-1bf7b3803bcf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_76.hex_05.Thm_OAI_UniversalTensorSquare_sg17472

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,6,5,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17472

end UniversalTensorSquare
end
end OAI
