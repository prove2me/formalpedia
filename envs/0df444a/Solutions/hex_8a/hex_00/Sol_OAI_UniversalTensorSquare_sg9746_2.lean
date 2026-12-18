-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9746
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:56.93049+00:00
-- url     : https://prove2.me/submissions/a8a96c58-65be-4802-9dcb-cbcc9aca51d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
