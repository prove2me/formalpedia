-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg232
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:11.623219+00:00
-- url     : https://prove2.me/submissions/589c4122-df86-496a-9381-833f34e287c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1] [5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg17

end UniversalTensorSquare
end
end OAI
