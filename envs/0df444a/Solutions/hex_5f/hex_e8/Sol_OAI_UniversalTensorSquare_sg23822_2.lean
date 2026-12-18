-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23822
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:34.102545+00:00
-- url     : https://prove2.me/submissions/2b1c0021-d32c-4745-8d94-e71221aeb976

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_f9.hex_e2.Thm_OAI_UniversalTensorSquare_sg9712

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9712

end UniversalTensorSquare
end
end OAI
