-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25685
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:27.512108+00:00
-- url     : https://prove2.me/submissions/c280f519-492e-445e-8664-818a52b2366c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_34.hex_ce.Thm_OAI_UniversalTensorSquare_sg8418
import Theorems.hex_9a.hex_fa.Thm_OAI_UniversalTensorSquare_sg10291

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,4,4,3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8418 _root_.OAI.UniversalTensorSquare.sg10291

end UniversalTensorSquare
end
end OAI
