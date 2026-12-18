-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25752
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:54.499234+00:00
-- url     : https://prove2.me/submissions/21e55e18-711b-43e5-8b37-a683da46ed50

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_7d.hex_04.Thm_OAI_UniversalTensorSquare_sg9476

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9476

end UniversalTensorSquare
end
end OAI
