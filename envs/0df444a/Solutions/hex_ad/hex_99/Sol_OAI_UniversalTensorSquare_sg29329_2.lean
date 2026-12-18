-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29329
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:25.092486+00:00
-- url     : https://prove2.me/submissions/b74a443d-b54f-42c7-91a2-335bfa66d7d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_b9.hex_60.Thm_OAI_UniversalTensorSquare_sg9925

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,4,4,4,4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9925

end UniversalTensorSquare
end
end OAI
