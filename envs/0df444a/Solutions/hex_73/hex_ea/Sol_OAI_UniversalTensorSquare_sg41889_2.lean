-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41889
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:22.892931+00:00
-- url     : https://prove2.me/submissions/57fd2baf-9c74-4fc8-9ce7-2e04784d985f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_87.hex_3e.Thm_OAI_UniversalTensorSquare_sg19110

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,6,6,5,5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg19110

end UniversalTensorSquare
end
end OAI
