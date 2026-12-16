-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5439
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:53.586191+00:00
-- url     : https://prove2.me/submissions/9b82fe4a-23cd-43f1-b605-7849cc0bb6bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_a3.hex_7d.Thm_OAI_UniversalTensorSquare_sg4968

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1] [5,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg4968

end UniversalTensorSquare
end
end OAI
