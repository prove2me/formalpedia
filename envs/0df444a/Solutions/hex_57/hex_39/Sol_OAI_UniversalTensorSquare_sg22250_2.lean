-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22250
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:58.751126+00:00
-- url     : https://prove2.me/submissions/9da65b24-bd38-42dd-924a-4b0eb922b099

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_7a.hex_19.Thm_OAI_UniversalTensorSquare_sg3914
import Theorems.hex_6a.hex_06.Thm_OAI_UniversalTensorSquare_sg6778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,5,4,4,3,3,2,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,4,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg3914
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6778

end UniversalTensorSquare
end
end OAI
