-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39944
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:56.23148+00:00
-- url     : https://prove2.me/submissions/2f1c8238-3f31-450f-a601-69dcc349a853

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_6b.hex_be.Thm_OAI_UniversalTensorSquare_sg17523

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,6,5,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17523

end UniversalTensorSquare
end
end OAI
