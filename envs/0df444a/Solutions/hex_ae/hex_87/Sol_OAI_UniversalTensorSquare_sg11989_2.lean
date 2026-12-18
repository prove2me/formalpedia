-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11989
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:46.398043+00:00
-- url     : https://prove2.me/submissions/c3198031-d3c4-4726-abfd-e8c49a14e4e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_26.hex_bd.Thm_OAI_UniversalTensorSquare_sg767
import Theorems.hex_f7.hex_cd.Thm_OAI_UniversalTensorSquare_sg2046

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,4,4,2,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [4,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg767
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2046

end UniversalTensorSquare
end
end OAI
