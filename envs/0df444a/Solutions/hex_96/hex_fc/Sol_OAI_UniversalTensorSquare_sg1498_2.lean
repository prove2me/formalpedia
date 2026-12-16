-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1498
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:37.553498+00:00
-- url     : https://prove2.me/submissions/c94f460a-cc3b-4674-b047-154aad1a2119

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2d.hex_46.Thm_OAI_UniversalTensorSquare_sg997

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,1,1,1,1] [3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg997

end UniversalTensorSquare
end
end OAI
