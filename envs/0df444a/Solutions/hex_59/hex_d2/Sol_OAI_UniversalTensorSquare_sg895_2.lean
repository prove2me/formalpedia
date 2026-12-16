-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.744951+00:00
-- url     : https://prove2.me/submissions/ed9ec994-1274-410a-a389-6ae2bf0dbd31

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1,1] [3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg589

end UniversalTensorSquare
end
end OAI
