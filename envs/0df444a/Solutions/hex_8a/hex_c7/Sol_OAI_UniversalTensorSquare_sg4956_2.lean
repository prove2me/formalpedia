-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4956
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.681735+00:00
-- url     : https://prove2.me/submissions/8d98b382-158d-4b9f-a78a-15b4c225fa3a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1,1,1] [4,4,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
