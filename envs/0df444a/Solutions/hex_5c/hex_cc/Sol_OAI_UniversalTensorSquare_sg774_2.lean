-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg774
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.102908+00:00
-- url     : https://prove2.me/submissions/8ea76b0a-f662-4b66-86ab-213e0473b36f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_c7.hex_9b.Thm_OAI_UniversalTensorSquare_sg88

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1] [4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg88

end UniversalTensorSquare
end
end OAI
