-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9626
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:54.851881+00:00
-- url     : https://prove2.me/submissions/ee6feffb-e7e3-49b2-b4ef-01eb4013e48a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_bb.Thm_OAI_UniversalTensorSquare_sg1430
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_sg1340

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [7,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1430 _root_.OAI.UniversalTensorSquare.sg1340

end UniversalTensorSquare
end
end OAI
