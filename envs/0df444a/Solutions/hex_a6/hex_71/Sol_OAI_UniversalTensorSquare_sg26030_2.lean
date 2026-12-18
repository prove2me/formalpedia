-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26030
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:52.246461+00:00
-- url     : https://prove2.me/submissions/9c48fb24-5c42-49ab-962b-35667c012b89

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_e9.hex_55.Thm_OAI_UniversalTensorSquare_sg10223

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,5,3,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10223

end UniversalTensorSquare
end
end OAI
