-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3726
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:35.891557+00:00
-- url     : https://prove2.me/submissions/816914a1-b057-4704-990f-89f85eb32ab8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1] [3,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
