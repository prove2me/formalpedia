-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36643
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:21.647623+00:00
-- url     : https://prove2.me/submissions/f22612ab-8bf0-4ae2-9aab-533826a13d08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_98.hex_3e.Thm_OAI_UniversalTensorSquare_sg19710

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,5,5,5,5,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19710

end UniversalTensorSquare
end
end OAI
