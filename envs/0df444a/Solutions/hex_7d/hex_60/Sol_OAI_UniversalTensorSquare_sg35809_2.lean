-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35809
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:29.767842+00:00
-- url     : https://prove2.me/submissions/d270032c-a2cd-4298-a956-9c7a485d84cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_28.hex_3c.Thm_OAI_UniversalTensorSquare_sg20526
import Theorems.hex_12.hex_d8.Thm_OAI_UniversalTensorSquare_sg17676

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,7,6,6,6,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20526 _root_.OAI.UniversalTensorSquare.sg17676

end UniversalTensorSquare
end
end OAI
