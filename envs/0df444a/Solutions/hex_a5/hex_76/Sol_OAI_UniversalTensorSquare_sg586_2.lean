-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg586
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:17.050826+00:00
-- url     : https://prove2.me/submissions/7a425029-7ac4-4f94-9807-3f9e67f074ad

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_25.hex_64.Thm_OAI_UniversalTensorSquare_sg54

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1] [1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg54

end UniversalTensorSquare
end
end OAI
