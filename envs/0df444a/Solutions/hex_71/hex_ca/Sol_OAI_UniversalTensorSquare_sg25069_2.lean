-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:46.994885+00:00
-- url     : https://prove2.me/submissions/ad6a31a6-f82e-491b-935d-557276101469

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100
import Theorems.hex_ec.hex_77.Thm_OAI_UniversalTensorSquare_sg6910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,7,6,2,2,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,3,3,3,3,3,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10100
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6910

end UniversalTensorSquare
end
end OAI
