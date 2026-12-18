-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22899
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:12.819516+00:00
-- url     : https://prove2.me/submissions/c53eb7b0-1999-4016-b9b7-ed5ddf1ae9f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151
import Theorems.hex_bc.hex_e8.Thm_OAI_UniversalTensorSquare_sg21071

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,2,2,2,2,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg151 _root_.OAI.UniversalTensorSquare.sg21071

end UniversalTensorSquare
end
end OAI
