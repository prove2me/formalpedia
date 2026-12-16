-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2758
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:19:57.291251+00:00
-- url     : https://prove2.me/submissions/3c5b256a-5d99-4492-99c0-aa38b7341fb1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_a1.hex_e7.Thm_OAI_UniversalTensorSquare_sg911

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1,1] [6,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg911

end UniversalTensorSquare
end
end OAI
