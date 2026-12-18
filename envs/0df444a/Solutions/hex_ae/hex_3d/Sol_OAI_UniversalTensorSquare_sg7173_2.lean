-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7173
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:13.462676+00:00
-- url     : https://prove2.me/submissions/f3a271a5-997f-432c-af59-740f0df5e3c9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_83.Thm_OAI_UniversalTensorSquare_sg1379
import Theorems.hex_75.hex_90.Thm_OAI_UniversalTensorSquare_sg596

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,6,5,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1379 _root_.OAI.UniversalTensorSquare.sg596

end UniversalTensorSquare
end
end OAI
