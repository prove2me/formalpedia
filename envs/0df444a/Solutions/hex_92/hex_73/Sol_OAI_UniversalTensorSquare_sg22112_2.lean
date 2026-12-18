-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22112
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:55.251186+00:00
-- url     : https://prove2.me/submissions/fe0f49c0-feae-4514-9b82-57d6ebda3e3f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c1.hex_f4.Thm_OAI_UniversalTensorSquare_sg5605
import Theorems.hex_e5.hex_ca.Thm_OAI_UniversalTensorSquare_sg6772

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,5,4,4,4,3,3,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg5605
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6772

end UniversalTensorSquare
end
end OAI
