-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:11.514556+00:00
-- url     : https://prove2.me/submissions/7176bb63-85f7-4f40-9cdb-de289fb03b00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [7,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [3,2,1,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg12

end UniversalTensorSquare
end
end OAI
