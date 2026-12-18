-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10297
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:45.92716+00:00
-- url     : https://prove2.me/submissions/f6804a3f-572d-4799-bda7-7bc16feebc31

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,5,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1337 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
