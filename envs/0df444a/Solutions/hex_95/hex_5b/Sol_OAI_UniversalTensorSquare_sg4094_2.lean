-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4094
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.672355+00:00
-- url     : https://prove2.me/submissions/8db4b659-e5b5-4b7d-89af-9de29c508b3b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_18.hex_a0.Thm_OAI_UniversalTensorSquare_sg814

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [6,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,1,1] [4,1,1] 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg814

end UniversalTensorSquare
end
end OAI
