-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23866
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:28.05987+00:00
-- url     : https://prove2.me/submissions/76f0591c-d4a2-4d88-9fb2-72c2a7a13098

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_51.hex_19.Thm_OAI_UniversalTensorSquare_sg6405
import Theorems.hex_56.hex_f7.Thm_OAI_UniversalTensorSquare_sg9067

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,5,4,3,3,3,3,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [6,4,4,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6405
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9067

end UniversalTensorSquare
end
end OAI
