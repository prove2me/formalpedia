-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24160
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:00.839064+00:00
-- url     : https://prove2.me/submissions/d753e991-2549-4fd0-93ea-081d5bafe88d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_63.hex_02.Thm_OAI_UniversalTensorSquare_sg10219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10219

end UniversalTensorSquare
end
end OAI
