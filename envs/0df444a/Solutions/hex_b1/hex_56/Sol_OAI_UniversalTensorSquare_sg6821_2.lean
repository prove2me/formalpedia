-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6821
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.362879+00:00
-- url     : https://prove2.me/submissions/eeea38fd-9922-4fef-8c57-25dbd4341a9e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589
import Theorems.hex_6c.hex_8c.Thm_OAI_UniversalTensorSquare_sg1425

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,5,5,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg589 _root_.OAI.UniversalTensorSquare.sg1425

end UniversalTensorSquare
end
end OAI
