-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41517
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.026206+00:00
-- url     : https://prove2.me/submissions/33189fde-bc43-4d23-b520-9c8420446105

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b9.hex_fe.Thm_OAI_UniversalTensorSquare_sg14386
import Theorems.hex_35.hex_f8.Thm_OAI_UniversalTensorSquare_sg18915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,6,6,5,5,5,4,2,2,2,1,1] := by
  have h12 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [9,7,5,5,4,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14386
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18915

end UniversalTensorSquare
end
end OAI
