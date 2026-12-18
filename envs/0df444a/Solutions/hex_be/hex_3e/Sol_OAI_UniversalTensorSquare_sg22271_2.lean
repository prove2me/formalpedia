-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22271
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:52.75735+00:00
-- url     : https://prove2.me/submissions/0e4c0d22-7655-419f-946d-f195471ebe12

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_8a.hex_8d.Thm_OAI_UniversalTensorSquare_sg7344

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,8,6,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7344

end UniversalTensorSquare
end
end OAI
