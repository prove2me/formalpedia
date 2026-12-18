-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.815031+00:00
-- url     : https://prove2.me/submissions/7b850484-9ce8-4b02-8177-8be34bfdb4ba

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_df.hex_8f.Thm_OAI_UniversalTensorSquare_sg5859

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [9,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5859

end UniversalTensorSquare
end
end OAI
