-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.258959+00:00
-- url     : https://prove2.me/submissions/3917c1b4-2865-49fd-a844-ce53cbe5b916

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_55.Thm_OAI_UniversalTensorSquare_sg4286
import Theorems.hex_34.hex_5e.Thm_OAI_UniversalTensorSquare_sg3533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,2,2,2,2,1,1,1,1,1,1,1,1,1] [8,6,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4286 _root_.OAI.UniversalTensorSquare.sg3533

end UniversalTensorSquare
end
end OAI
