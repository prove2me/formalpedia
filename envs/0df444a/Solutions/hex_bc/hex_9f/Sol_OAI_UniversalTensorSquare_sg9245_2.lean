-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.720767+00:00
-- url     : https://prove2.me/submissions/ea0bea4e-7598-4f38-933c-a97e5a26b5ae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_65.Thm_OAI_UniversalTensorSquare_sg1945
import Theorems.hex_c1.hex_30.Thm_OAI_UniversalTensorSquare_sg840

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1945 _root_.OAI.UniversalTensorSquare.sg840

end UniversalTensorSquare
end
end OAI
