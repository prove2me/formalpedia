-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4988
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.548582+00:00
-- url     : https://prove2.me/submissions/d9cedfe7-630b-4174-ab7f-8f7f3f3f624c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_c2.Thm_OAI_UniversalTensorSquare_sg358
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,4,2,1,1] [4,4,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg358 _root_.OAI.UniversalTensorSquare.sg588

end UniversalTensorSquare
end
end OAI
