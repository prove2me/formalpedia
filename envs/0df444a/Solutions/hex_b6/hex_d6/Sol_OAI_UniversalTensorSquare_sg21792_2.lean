-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21792
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:52.797511+00:00
-- url     : https://prove2.me/submissions/2b34e0a6-3399-46f4-9add-0c88f0821ab2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_10.Thm_OAI_UniversalTensorSquare_sg3258
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_80.hex_66.Thm_OAI_UniversalTensorSquare_sg6647

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,5,4,3,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1] [4,4,4,4,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3258 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6647

end UniversalTensorSquare
end
end OAI
