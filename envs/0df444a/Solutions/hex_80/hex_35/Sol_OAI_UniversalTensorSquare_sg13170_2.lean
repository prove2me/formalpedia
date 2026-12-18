-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:54.511489+00:00
-- url     : https://prove2.me/submissions/78f832e6-4082-4f04-a231-c06a927c5f38

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f6.hex_c6.Thm_OAI_UniversalTensorSquare_sg1639
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,6,6,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1639 _root_.OAI.UniversalTensorSquare.sg2550

end UniversalTensorSquare
end
end OAI
