-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:07.39214+00:00
-- url     : https://prove2.me/submissions/7768a16c-d68c-4dbd-83ec-2c030fefdfd1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_df.hex_e0.Thm_OAI_UniversalTensorSquare_sg13511
import Theorems.hex_00.hex_c7.Thm_OAI_UniversalTensorSquare_sg20716

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,7,6,4,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,4,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg13511
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20716

end UniversalTensorSquare
end
end OAI
