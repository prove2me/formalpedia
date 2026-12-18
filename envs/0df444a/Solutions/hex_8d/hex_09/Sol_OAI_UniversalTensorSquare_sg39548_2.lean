-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39548
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:42.76526+00:00
-- url     : https://prove2.me/submissions/33c5e17d-5071-4f26-88a9-ca4365a49193

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_4e.hex_f8.Thm_OAI_UniversalTensorSquare_sg8057

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,5,5,5,4,3,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,4,3,2,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,4,4,4,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg838 _root_.OAI.UniversalTensorSquare.sg20316
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8057

end UniversalTensorSquare
end
end OAI
