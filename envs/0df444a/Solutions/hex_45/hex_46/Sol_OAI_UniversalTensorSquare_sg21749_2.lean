-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21749
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:07.525496+00:00
-- url     : https://prove2.me/submissions/03d5498b-f80e-48aa-8361-4c2789a77a69

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_a0.Thm_OAI_UniversalTensorSquare_sg6162
import Theorems.hex_12.hex_c1.Thm_OAI_UniversalTensorSquare_sg7580

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,6,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6162 _root_.OAI.UniversalTensorSquare.sg7580

end UniversalTensorSquare
end
end OAI
