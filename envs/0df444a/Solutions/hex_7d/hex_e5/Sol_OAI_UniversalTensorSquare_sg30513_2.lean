-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30513
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:40.807488+00:00
-- url     : https://prove2.me/submissions/f282f93d-9c0e-40cc-bc20-598cda46fd7e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_55.hex_42.Thm_OAI_UniversalTensorSquare_sg9798

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,4,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9798

end UniversalTensorSquare
end
end OAI
