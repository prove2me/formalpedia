-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11208
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.237766+00:00
-- url     : https://prove2.me/submissions/b9cb4b8d-6f64-469e-90cc-852c31c91a8f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_65.Thm_OAI_UniversalTensorSquare_sg1945
import Theorems.hex_bd.hex_3e.Thm_OAI_UniversalTensorSquare_sg1500

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1945 _root_.OAI.UniversalTensorSquare.sg1500

end UniversalTensorSquare
end
end OAI
