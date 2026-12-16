-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2912
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:17.264671+00:00
-- url     : https://prove2.me/submissions/99653b5c-e520-4bf4-a496-ad8c3019f3d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,2,1,1] [4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg36 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
