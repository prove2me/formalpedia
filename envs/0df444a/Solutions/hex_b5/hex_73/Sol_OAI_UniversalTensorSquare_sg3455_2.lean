-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3455
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:46.455193+00:00
-- url     : https://prove2.me/submissions/d51b7047-ea68-4ecd-a390-2451cb4d90a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_3d.hex_33.Thm_OAI_UniversalTensorSquare_sg378

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,2] [5,5,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,2,2,1] [2,2,2,1] 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg378

end UniversalTensorSquare
end
end OAI
