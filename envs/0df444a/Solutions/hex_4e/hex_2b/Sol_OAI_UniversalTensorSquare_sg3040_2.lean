-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:21.470977+00:00
-- url     : https://prove2.me/submissions/16337c3c-11c2-4169-9527-ceb5606fccf6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [5,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg615 _root_.OAI.UniversalTensorSquare.sg36

end UniversalTensorSquare
end
end OAI
