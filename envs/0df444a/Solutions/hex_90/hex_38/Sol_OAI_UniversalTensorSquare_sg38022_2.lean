-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.08207+00:00
-- url     : https://prove2.me/submissions/45b445a4-7a63-4939-84c3-961af6b4041d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_4c.hex_03.Thm_OAI_UniversalTensorSquare_sg14232

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,5,4,2,2,2,2,2,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [7,6,3,3,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14232

end UniversalTensorSquare
end
end OAI
