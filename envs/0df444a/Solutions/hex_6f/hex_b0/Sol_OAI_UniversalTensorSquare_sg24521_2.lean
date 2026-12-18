-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24521
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:24.410079+00:00
-- url     : https://prove2.me/submissions/00c915eb-d304-43c4-8359-c98a3f8c13e3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_07.hex_d5.Thm_OAI_UniversalTensorSquare_sg6401
import Theorems.hex_2c.hex_97.Thm_OAI_UniversalTensorSquare_sg8167

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,4,4,4,4,2,2,1,1] := by
  have h12 : RowSquare [8,6,1,1,1,1,1,1,1,1] [6,4,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg6401
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8167

end UniversalTensorSquare
end
end OAI
