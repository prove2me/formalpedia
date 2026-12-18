-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32349
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:16.642344+00:00
-- url     : https://prove2.me/submissions/f2d6b72d-d037-4ff4-9794-0c6ff69834c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_9b.hex_b5.Thm_OAI_UniversalTensorSquare_sg18299

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,7,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18299

end UniversalTensorSquare
end
end OAI
