-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15773
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.748331+00:00
-- url     : https://prove2.me/submissions/e6831fd8-b31e-4650-9a87-9d1c3951a40e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_fc.Thm_OAI_UniversalTensorSquare_sg3725
import Theorems.hex_22.hex_2f.Thm_OAI_UniversalTensorSquare_sg4041

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,7,6,6,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3725 _root_.OAI.UniversalTensorSquare.sg4041

end UniversalTensorSquare
end
end OAI
