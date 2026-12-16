-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:14.368043+00:00
-- url     : https://prove2.me/submissions/d6817f0c-c6ab-4b11-b5c6-404024b69e70

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,1,1,1] [3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg17

end UniversalTensorSquare
end
end OAI
