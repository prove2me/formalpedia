-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23823
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:58.084621+00:00
-- url     : https://prove2.me/submissions/e52a031f-4b40-48a8-963b-ca2fc662e1db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_ba.hex_b1.Thm_OAI_UniversalTensorSquare_sg5439
import Theorems.hex_6e.hex_c5.Thm_OAI_UniversalTensorSquare_sg9195

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,4,4,3,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,4,4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5439
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9195

end UniversalTensorSquare
end
end OAI
