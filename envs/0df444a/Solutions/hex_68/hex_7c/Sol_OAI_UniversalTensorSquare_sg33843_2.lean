-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33843
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:26.49307+00:00
-- url     : https://prove2.me/submissions/f3a79eea-eed8-4b3a-b7bc-a2964aab391b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_b5.hex_75.Thm_OAI_UniversalTensorSquare_sg18924

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,4,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg18924

end UniversalTensorSquare
end
end OAI
