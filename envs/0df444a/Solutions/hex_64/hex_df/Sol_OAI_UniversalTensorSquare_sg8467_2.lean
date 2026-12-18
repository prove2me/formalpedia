-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8467
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:46.43163+00:00
-- url     : https://prove2.me/submissions/668c7c62-252c-42fb-93ad-9840238736b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6f.hex_7c.Thm_OAI_UniversalTensorSquare_sg551
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,2,1,1,1,1,1,1] [4,4,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg551 _root_.OAI.UniversalTensorSquare.sg1756

end UniversalTensorSquare
end
end OAI
