-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12033
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:16.479563+00:00
-- url     : https://prove2.me/submissions/e1f1a351-139e-46dc-8d82-b6f96a3aa65c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_0e.hex_00.Thm_OAI_UniversalTensorSquare_sg460
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,6,4,3,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [5,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg460
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
