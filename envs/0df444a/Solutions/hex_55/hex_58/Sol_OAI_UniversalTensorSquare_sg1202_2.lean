-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:32.718301+00:00
-- url     : https://prove2.me/submissions/51d1215c-2679-4bac-b021-cf7a5f6cc28e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_a4.hex_b2.Thm_OAI_UniversalTensorSquare_sg940

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1] [3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg940

end UniversalTensorSquare
end
end OAI
