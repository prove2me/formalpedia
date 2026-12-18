-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26679
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:05.124187+00:00
-- url     : https://prove2.me/submissions/d5c7a9a1-cc56-46bd-a4c1-a0ed593f324f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_18.hex_bb.Thm_OAI_UniversalTensorSquare_sg10215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,5,4,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10215

end UniversalTensorSquare
end
end OAI
