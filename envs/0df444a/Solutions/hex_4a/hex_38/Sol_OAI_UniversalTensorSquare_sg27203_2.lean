-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27203
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:21.624181+00:00
-- url     : https://prove2.me/submissions/7e56e3c4-17e7-4139-ab3c-dc42edf1b8df

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_9e.hex_3e.Thm_OAI_UniversalTensorSquare_sg10403

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,4,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10403

end UniversalTensorSquare
end
end OAI
