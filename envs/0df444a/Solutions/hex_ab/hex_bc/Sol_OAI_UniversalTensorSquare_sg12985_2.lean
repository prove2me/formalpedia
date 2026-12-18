-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12985
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:38.526983+00:00
-- url     : https://prove2.me/submissions/b3ecc535-4fa0-4d67-acdb-eb9d3833b4ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_05.hex_db.Thm_OAI_UniversalTensorSquare_sg1175
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,3,2,2,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [10,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg1175
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
