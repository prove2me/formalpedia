-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:27.089658+00:00
-- url     : https://prove2.me/submissions/f6305bbd-400d-403e-a46c-557b2d1569b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_2e.Thm_OAI_UniversalTensorSquare_sg7453
import Theorems.hex_bf.hex_53.Thm_OAI_UniversalTensorSquare_sg11279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7453 _root_.OAI.UniversalTensorSquare.sg11279

end UniversalTensorSquare
end
end OAI
