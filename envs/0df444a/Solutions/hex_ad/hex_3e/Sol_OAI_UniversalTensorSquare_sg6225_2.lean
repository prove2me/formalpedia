-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:44.472848+00:00
-- url     : https://prove2.me/submissions/73fd75b4-c63c-49f7-9bb2-958f49c3246e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_90.Thm_OAI_UniversalTensorSquare_sg596
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [5,5,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg596 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
