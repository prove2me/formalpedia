-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg779
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.284033+00:00
-- url     : https://prove2.me/submissions/814a52e2-9e48-4960-9365-ca7909ec267b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1] [5,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg34 _root_.OAI.UniversalTensorSquare.sg36

end UniversalTensorSquare
end
end OAI
