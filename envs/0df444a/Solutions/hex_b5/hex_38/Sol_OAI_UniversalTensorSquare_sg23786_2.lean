-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23786
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:33.241907+00:00
-- url     : https://prove2.me/submissions/a0ccaa82-6f2d-43c4-a922-7077029bbfe4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_72.hex_5c.Thm_OAI_UniversalTensorSquare_sg9974

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,4,4,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9974

end UniversalTensorSquare
end
end OAI
