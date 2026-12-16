-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:14.241608+00:00
-- url     : https://prove2.me/submissions/94cfb248-8a93-4db0-9720-d8170f6f15f5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1] [1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg12

end UniversalTensorSquare
end
end OAI
