-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29627
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:44.105903+00:00
-- url     : https://prove2.me/submissions/c92d6557-ab81-471e-8996-75d5a6479893

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_a6.hex_aa.Thm_OAI_UniversalTensorSquare_sg10300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,4,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10300

end UniversalTensorSquare
end
end OAI
