-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6790
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.42431+00:00
-- url     : https://prove2.me/submissions/269137b4-f0cd-4dcb-a9d2-722ec630ee98

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587
import Theorems.hex_d4.hex_73.Thm_OAI_UniversalTensorSquare_sg1418

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg587 _root_.OAI.UniversalTensorSquare.sg1418

end UniversalTensorSquare
end
end OAI
