-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24199
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:02.157373+00:00
-- url     : https://prove2.me/submissions/8e215abe-e0c8-4194-bc2e-3215e6d21c49

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_13.Thm_OAI_UniversalTensorSquare_sg8500
import Theorems.hex_5a.hex_d9.Thm_OAI_UniversalTensorSquare_sg10222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8500 _root_.OAI.UniversalTensorSquare.sg10222

end UniversalTensorSquare
end
end OAI
