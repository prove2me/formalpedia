-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23388
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.188085+00:00
-- url     : https://prove2.me/submissions/a2baa980-74e3-46af-aaa9-1760e9c7e3c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_09.hex_5d.Thm_OAI_UniversalTensorSquare_sg14718
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,4,3,2,2,2,2,2,1,1] [8,7,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg14718
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5

end UniversalTensorSquare
end
end OAI
