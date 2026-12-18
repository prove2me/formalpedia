-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9554
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:23.338472+00:00
-- url     : https://prove2.me/submissions/dcb7fe3a-03d6-4b4a-b0d7-f05a75d511ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_bb.Thm_OAI_UniversalTensorSquare_sg1430
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1430 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
