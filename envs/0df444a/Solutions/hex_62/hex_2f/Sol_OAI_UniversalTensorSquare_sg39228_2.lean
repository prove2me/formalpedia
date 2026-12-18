-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39228
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:22.670522+00:00
-- url     : https://prove2.me/submissions/d107dd60-104b-40f5-9060-7beb6a399f84

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8a.hex_9f.Thm_OAI_UniversalTensorSquare_sg19576
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_fa.hex_0e.Thm_OAI_UniversalTensorSquare_sg14130

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,4,4,3,3,2,2,1] := by
  have h12 : RowSquare [10,8,4,3,2,1,1,1,1,1,1,1,1] [6,5,3,3,3,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19576 _root_.OAI.UniversalTensorSquare.sg17
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14130

end UniversalTensorSquare
end
end OAI
