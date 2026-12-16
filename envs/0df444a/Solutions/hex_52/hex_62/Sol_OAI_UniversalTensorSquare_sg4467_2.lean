-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4467
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:24.9792+00:00
-- url     : https://prove2.me/submissions/ab01cc49-f4e2-4d5b-8b0f-8efd0bb795df

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_57.Thm_OAI_UniversalTensorSquare_sg97
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,1,1,1,1] [4,4,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg97 _root_.OAI.UniversalTensorSquare.sg890

end UniversalTensorSquare
end
end OAI
