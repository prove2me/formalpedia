-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34166
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:55.775208+00:00
-- url     : https://prove2.me/submissions/d05a3b0f-7505-4d97-9899-e7bf9b28e2d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_9a.hex_f7.Thm_OAI_UniversalTensorSquare_sg17305

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,4,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17305

end UniversalTensorSquare
end
end OAI
