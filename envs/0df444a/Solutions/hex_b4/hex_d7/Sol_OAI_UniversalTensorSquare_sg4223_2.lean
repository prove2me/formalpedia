-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4223
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:25.889027+00:00
-- url     : https://prove2.me/submissions/501deb17-d3b1-4212-a441-d5f68efba46d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_23.hex_43.Thm_OAI_UniversalTensorSquare_sg475
import Theorems.hex_bf.hex_1c.Thm_OAI_UniversalTensorSquare_sg181

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2,1] [4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg475 _root_.OAI.UniversalTensorSquare.sg181

end UniversalTensorSquare
end
end OAI
