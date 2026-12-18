-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25898
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:01.040934+00:00
-- url     : https://prove2.me/submissions/9c7c1b2b-cc25-4719-a7ad-60199864ecc9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_53.hex_0c.Thm_OAI_UniversalTensorSquare_sg68
import Theorems.hex_13.hex_81.Thm_OAI_UniversalTensorSquare_sg21317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,6,3,3,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [4,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg68
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21317

end UniversalTensorSquare
end
end OAI
