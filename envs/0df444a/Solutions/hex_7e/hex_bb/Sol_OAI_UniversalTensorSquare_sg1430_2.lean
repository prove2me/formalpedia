-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1430
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:30.172578+00:00
-- url     : https://prove2.me/submissions/c6b75c38-6a46-49fe-9e73-493e86e34b4d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_43.hex_59.Thm_OAI_UniversalTensorSquare_sg616

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,1,1] [4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg616

end UniversalTensorSquare
end
end OAI
