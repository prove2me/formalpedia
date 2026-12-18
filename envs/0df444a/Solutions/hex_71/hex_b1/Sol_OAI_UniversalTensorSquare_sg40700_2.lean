-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40700
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:49.301696+00:00
-- url     : https://prove2.me/submissions/fa26b162-3e59-47cb-8c6e-de49e837dcad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_17.hex_cc.Thm_OAI_UniversalTensorSquare_sg17693

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,8,6,6,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17693

end UniversalTensorSquare
end
end OAI
