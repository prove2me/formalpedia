-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35495
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:42.57063+00:00
-- url     : https://prove2.me/submissions/99d8656b-06e1-488f-97ab-7fa8b7299f32

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_e4.hex_30.Thm_OAI_UniversalTensorSquare_sg13721

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,6,5,5,4,2,2,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [6,5,5,5,4,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20533
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13721

end UniversalTensorSquare
end
end OAI
