-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32976
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:58.529698+00:00
-- url     : https://prove2.me/submissions/ff66a668-512f-4810-86b6-cfe2fffa0938

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_49.Thm_OAI_UniversalTensorSquare_sg15636
import Theorems.hex_08.hex_68.Thm_OAI_UniversalTensorSquare_sg14134
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,9,7,4,4,3,2,1,1,1] := by
  have h12 : RowSquare [12,12,5,5,4,3,2,2,2,2,2,2,2,1,1] [10,9,8,8,6,4,4,3,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15636 _root_.OAI.UniversalTensorSquare.sg14134
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
