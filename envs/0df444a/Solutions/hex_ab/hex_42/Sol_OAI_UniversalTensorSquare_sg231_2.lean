-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg231
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:11.523498+00:00
-- url     : https://prove2.me/submissions/90f8c5f9-183a-45f6-8e2c-4edc7694c178

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1] [5,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
