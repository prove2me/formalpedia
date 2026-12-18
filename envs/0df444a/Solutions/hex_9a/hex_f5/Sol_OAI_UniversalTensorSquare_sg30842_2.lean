-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30842
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:28.434482+00:00
-- url     : https://prove2.me/submissions/81a7b0d0-e670-4cac-ab30-c2c0d3d10eed

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466
import Theorems.hex_94.hex_13.Thm_OAI_UniversalTensorSquare_sg10387

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8466 _root_.OAI.UniversalTensorSquare.sg10387

end UniversalTensorSquare
end
end OAI
