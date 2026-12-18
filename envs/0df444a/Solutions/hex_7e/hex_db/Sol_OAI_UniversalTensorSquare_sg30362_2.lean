-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30362
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:56.246206+00:00
-- url     : https://prove2.me/submissions/14c7cd6c-3d41-4751-b880-0b099702ef39

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_7b.hex_a1.Thm_OAI_UniversalTensorSquare_sg8538

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,4,4,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [10,4,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg5275
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8538

end UniversalTensorSquare
end
end OAI
