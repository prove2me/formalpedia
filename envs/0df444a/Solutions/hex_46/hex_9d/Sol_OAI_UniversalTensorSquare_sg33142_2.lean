-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:07.298287+00:00
-- url     : https://prove2.me/submissions/68b19075-f317-42ce-8397-0eff899ea6ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_df.hex_e0.Thm_OAI_UniversalTensorSquare_sg13511
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,7,6,3,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,4,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg13511
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20713

end UniversalTensorSquare
end
end OAI
