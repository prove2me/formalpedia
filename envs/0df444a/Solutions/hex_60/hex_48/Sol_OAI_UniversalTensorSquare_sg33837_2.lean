-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33837
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:26.057003+00:00
-- url     : https://prove2.me/submissions/e69407b5-4f49-4f17-8b08-7c951c496a9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_1d.hex_be.Thm_OAI_UniversalTensorSquare_sg17312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17312

end UniversalTensorSquare
end
end OAI
