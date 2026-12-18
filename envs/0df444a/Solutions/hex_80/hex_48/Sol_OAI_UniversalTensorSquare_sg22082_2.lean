-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:34.962382+00:00
-- url     : https://prove2.me/submissions/6c3a041d-15b2-4da7-9f82-0c06fdccff2a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_c6.hex_6a.Thm_OAI_UniversalTensorSquare_sg7316

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,8,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7316

end UniversalTensorSquare
end
end OAI
