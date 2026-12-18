-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6502
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:03.225758+00:00
-- url     : https://prove2.me/submissions/f2d94b08-0913-4acc-8f2b-82f8125409e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [9] (by decide)) _root_.OAI.UniversalTensorSquare.sg718

end UniversalTensorSquare
end
end OAI
