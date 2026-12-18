-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38421
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:40.620241+00:00
-- url     : https://prove2.me/submissions/ffeb780f-6c8d-4aa4-9f91-3cc9ef4f7327

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_d3.hex_21.Thm_OAI_UniversalTensorSquare_sg17429

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,5,5,5,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20509 _root_.OAI.UniversalTensorSquare.sg17429

end UniversalTensorSquare
end
end OAI
