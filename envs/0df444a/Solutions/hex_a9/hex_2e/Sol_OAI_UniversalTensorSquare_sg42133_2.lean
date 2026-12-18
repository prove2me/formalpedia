-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42133
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:33.754275+00:00
-- url     : https://prove2.me/submissions/48d9a78c-cb35-49c8-8ecd-fefe57c2a860

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_c0.hex_0c.Thm_OAI_UniversalTensorSquare_sg16445

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,7,6,6,4,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16445

end UniversalTensorSquare
end
end OAI
