-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:34.99287+00:00
-- url     : https://prove2.me/submissions/e9dcafa4-9636-42c9-8bf2-676c0c6e03bb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_2a.hex_3b.Thm_OAI_UniversalTensorSquare_sg6834

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,6,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6834

end UniversalTensorSquare
end
end OAI
