-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1966
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:59.265573+00:00
-- url     : https://prove2.me/submissions/ce673a65-2ef0-40ba-b774-8902a735c3a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_a1.hex_1c.Thm_OAI_UniversalTensorSquare_sg1036

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1] [5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg1036

end UniversalTensorSquare
end
end OAI
