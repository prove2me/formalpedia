-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42681
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:20.855034+00:00
-- url     : https://prove2.me/submissions/1e262331-c36a-43c3-8713-7c144052341e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg20728
import Theorems.hex_c2.hex_bd.Thm_OAI_UniversalTensorSquare_sg16476

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,6,6,6,4,4,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20728 _root_.OAI.UniversalTensorSquare.sg16476

end UniversalTensorSquare
end
end OAI
