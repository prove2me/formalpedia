-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:47.585201+00:00
-- url     : https://prove2.me/submissions/c02b7e28-c1d6-4231-892b-757c807a54e7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_2d.hex_c7.Thm_OAI_UniversalTensorSquare_sg17688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,7,6,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17688

end UniversalTensorSquare
end
end OAI
