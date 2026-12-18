-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.849329+00:00
-- url     : https://prove2.me/submissions/d527f866-2c5c-4f9f-90fe-762cc05c12dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_a9.Thm_OAI_UniversalTensorSquare_sg2302
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2302 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
