-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4377
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:22.19248+00:00
-- url     : https://prove2.me/submissions/5eb88085-7f84-4eeb-a390-1ea063df6a26

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1,1,1] [3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg890

end UniversalTensorSquare
end
end OAI
