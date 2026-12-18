-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25892
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:01.115047+00:00
-- url     : https://prove2.me/submissions/c5e1c366-2931-4aca-b631-595fbea6f1e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_13.hex_81.Thm_OAI_UniversalTensorSquare_sg21317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,6,2,2,2,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [5,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21317

end UniversalTensorSquare
end
end OAI
