-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:58.765974+00:00
-- url     : https://prove2.me/submissions/fbd442b6-ff38-423d-809b-76035cc36019

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_3d.hex_33.Thm_OAI_UniversalTensorSquare_sg378

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,1,1,1,1,1] [4,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg378

end UniversalTensorSquare
end
end OAI
