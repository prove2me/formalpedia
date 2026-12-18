-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30640
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:26.752639+00:00
-- url     : https://prove2.me/submissions/cc8d58fc-6d3d-490b-8a0c-f1acf9d56467

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_21.hex_3e.Thm_OAI_UniversalTensorSquare_sg9801

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,8,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9801

end UniversalTensorSquare
end
end OAI
