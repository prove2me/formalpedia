-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4197
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.938892+00:00
-- url     : https://prove2.me/submissions/40a47c6d-3588-4abd-89b1-4e08ec889c54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,1,1,1] [4,4,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2,2] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg890

end UniversalTensorSquare
end
end OAI
