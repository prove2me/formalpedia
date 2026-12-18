-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17188
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:33.480999+00:00
-- url     : https://prove2.me/submissions/75394846-05f9-447c-bc3b-585cab12bdf0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5e.hex_7f.Thm_OAI_UniversalTensorSquare_sg2633
import Theorems.hex_06.hex_72.Thm_OAI_UniversalTensorSquare_sg4958

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,5,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2633 _root_.OAI.UniversalTensorSquare.sg4958

end UniversalTensorSquare
end
end OAI
