-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23896
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:59.685072+00:00
-- url     : https://prove2.me/submissions/9421bd93-52f0-41eb-b766-b3d11dcb5a6c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_b2.hex_e3.Thm_OAI_UniversalTensorSquare_sg9933

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,5,5,5,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9933

end UniversalTensorSquare
end
end OAI
