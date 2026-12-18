-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:59.792715+00:00
-- url     : https://prove2.me/submissions/c3b39f8d-b2df-41a7-b0d5-41117dc9a3e1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_39.hex_27.Thm_OAI_UniversalTensorSquare_sg10242

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,5,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10242

end UniversalTensorSquare
end
end OAI
