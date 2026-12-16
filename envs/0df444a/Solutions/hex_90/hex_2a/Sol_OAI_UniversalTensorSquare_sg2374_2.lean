-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2374
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:07.514938+00:00
-- url     : https://prove2.me/submissions/bc4ab3a2-ef2c-40e0-a3fb-19006bb13074

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1] [3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
