-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38444
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:42.531491+00:00
-- url     : https://prove2.me/submissions/f38e3a86-cfec-459e-b5d2-cee0ce6cb6ae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_2f.hex_a6.Thm_OAI_UniversalTensorSquare_sg17457

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,5,4,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17457

end UniversalTensorSquare
end
end OAI
