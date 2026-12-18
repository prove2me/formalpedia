-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23321
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.826522+00:00
-- url     : https://prove2.me/submissions/fee8ec50-c384-4cb1-ac64-a6fe6e5c5a70

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_43.Thm_OAI_UniversalTensorSquare_sg6369
import Theorems.hex_df.hex_f8.Thm_OAI_UniversalTensorSquare_sg7165

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,4,4,3,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6369 _root_.OAI.UniversalTensorSquare.sg7165

end UniversalTensorSquare
end
end OAI
