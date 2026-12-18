-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10476
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:51.138798+00:00
-- url     : https://prove2.me/submissions/65aebe55-7127-409e-817e-0d8f55fc1a80

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_df.Thm_OAI_UniversalTensorSquare_sg1342
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [8,6,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1342 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
