-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4438
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:24.908498+00:00
-- url     : https://prove2.me/submissions/b682b989-9492-4d20-8d34-6f9ff149d8f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,2,1,1,1] [3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
