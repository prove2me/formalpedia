-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:45.580489+00:00
-- url     : https://prove2.me/submissions/0709ff3d-31e5-432a-a1b3-bad10a68a100

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_5c.hex_98.Thm_OAI_UniversalTensorSquare_sg10279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10279

end UniversalTensorSquare
end
end OAI
