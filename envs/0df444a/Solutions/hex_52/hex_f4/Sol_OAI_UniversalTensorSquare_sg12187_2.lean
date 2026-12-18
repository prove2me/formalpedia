-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12187
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:58.888503+00:00
-- url     : https://prove2.me/submissions/27e0aba6-0a68-44e3-b69d-3fca8c31c9d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586
import Theorems.hex_c1.hex_65.Thm_OAI_UniversalTensorSquare_sg768

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,7,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2586 _root_.OAI.UniversalTensorSquare.sg768

end UniversalTensorSquare
end
end OAI
