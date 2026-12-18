-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17540
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:35.24777+00:00
-- url     : https://prove2.me/submissions/39904683-dbbe-4175-ba44-d05000b1ab85

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_10.Thm_OAI_UniversalTensorSquare_sg3581
import Theorems.hex_38.hex_b1.Thm_OAI_UniversalTensorSquare_sg4198

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3581 _root_.OAI.UniversalTensorSquare.sg4198

end UniversalTensorSquare
end
end OAI
