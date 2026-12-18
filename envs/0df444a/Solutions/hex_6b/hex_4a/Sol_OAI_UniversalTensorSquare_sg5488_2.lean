-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5488
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.113399+00:00
-- url     : https://prove2.me/submissions/4ebd1b12-2dd2-45c1-a2c3-88a9ca019b37

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_56.hex_65.Thm_OAI_UniversalTensorSquare_sg1945

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1] [7,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,1,1] [3,1,1,1] 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg1945

end UniversalTensorSquare
end
end OAI
