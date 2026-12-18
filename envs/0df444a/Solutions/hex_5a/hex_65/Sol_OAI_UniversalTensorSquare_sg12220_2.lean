-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12220
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:38.252192+00:00
-- url     : https://prove2.me/submissions/6971697e-403d-4822-98f7-6a77c9193596

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3f.hex_27.Thm_OAI_UniversalTensorSquare_sg50
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,4,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [3,3,1,1,1,1] [7,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg50 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2586

end UniversalTensorSquare
end
end OAI
