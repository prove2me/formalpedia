-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21978
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:15.527965+00:00
-- url     : https://prove2.me/submissions/ed024eda-74aa-4afe-a946-276b2f5fd831

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_29.hex_3f.Thm_OAI_UniversalTensorSquare_sg7318

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,6,4,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7318

end UniversalTensorSquare
end
end OAI
