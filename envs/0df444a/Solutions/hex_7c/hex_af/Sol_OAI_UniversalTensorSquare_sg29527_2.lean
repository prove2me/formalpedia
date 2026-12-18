-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29527
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:42.941002+00:00
-- url     : https://prove2.me/submissions/74507de0-b2c0-43f8-8a9a-fd4075192c3c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_23.Thm_OAI_UniversalTensorSquare_sg8753
import Theorems.hex_5a.hex_68.Thm_OAI_UniversalTensorSquare_sg9479

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,5,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8753 _root_.OAI.UniversalTensorSquare.sg9479

end UniversalTensorSquare
end
end OAI
