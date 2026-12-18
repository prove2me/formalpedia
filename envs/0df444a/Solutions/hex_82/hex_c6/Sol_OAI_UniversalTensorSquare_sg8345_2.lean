-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8345
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:45.165946+00:00
-- url     : https://prove2.me/submissions/c4252e44-01a0-44d4-9bec-95ed192aa63e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0f.hex_7e.Thm_OAI_UniversalTensorSquare_sg1683
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,3,2,1,1,1,1,1,1] [3,2,2,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1683 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
