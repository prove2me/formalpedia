-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23878
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:14.795889+00:00
-- url     : https://prove2.me/submissions/02eed474-71e8-4a6e-a650-96056b0c7010

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748
import Theorems.hex_15.hex_f4.Thm_OAI_UniversalTensorSquare_sg9035

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,5,4,4,4,4,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [5,4,4,4,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg4748
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9035

end UniversalTensorSquare
end
end OAI
