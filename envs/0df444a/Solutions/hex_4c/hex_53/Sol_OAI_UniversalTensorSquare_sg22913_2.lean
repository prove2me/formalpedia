-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22913
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:09.225479+00:00
-- url     : https://prove2.me/submissions/551bedab-2954-4318-b7a8-24094b9b0975

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_5d.hex_68.Thm_OAI_UniversalTensorSquare_sg19571

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,3,3,2,2,2,2,2,2,2,2,1] := by
  have h12 : RowSquare [4,2,1,1] [4,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg67
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19571

end UniversalTensorSquare
end
end OAI
