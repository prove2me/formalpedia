-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25323
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:24.549514+00:00
-- url     : https://prove2.me/submissions/6b694c64-24c2-4cbf-b515-96b4d1d121bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398
import Theorems.hex_39.hex_8c.Thm_OAI_UniversalTensorSquare_sg8126

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,7,5,2,2,2,1] := by
  have h12 : RowSquare [8,6,1,1,1,1,1,1,1,1] [4,4,4,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg6398
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8126

end UniversalTensorSquare
end
end OAI
