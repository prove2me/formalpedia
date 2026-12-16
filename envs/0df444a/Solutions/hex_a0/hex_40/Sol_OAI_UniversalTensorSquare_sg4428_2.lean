-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4428
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:24.808642+00:00
-- url     : https://prove2.me/submissions/291bd3d0-35fd-4afa-ac28-64e799704b01

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_56.hex_91.Thm_OAI_UniversalTensorSquare_sg1750

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,2,1,1,1,1,1] [5,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg1750

end UniversalTensorSquare
end
end OAI
