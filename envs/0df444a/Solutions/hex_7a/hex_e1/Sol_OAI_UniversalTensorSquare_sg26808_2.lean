-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26808
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:28.060322+00:00
-- url     : https://prove2.me/submissions/fd4b5b1f-4a1f-4618-8d07-da9354ec8665

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_a7.hex_de.Thm_OAI_UniversalTensorSquare_sg9716

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,3,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9716

end UniversalTensorSquare
end
end OAI
