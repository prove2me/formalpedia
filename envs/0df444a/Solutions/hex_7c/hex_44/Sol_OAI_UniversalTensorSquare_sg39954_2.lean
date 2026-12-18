-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39954
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:09.36166+00:00
-- url     : https://prove2.me/submissions/a8e7aa94-fa8c-4cae-bea5-7bfb7c34dee4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_45.hex_9f.Thm_OAI_UniversalTensorSquare_sg15773

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,7,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15773

end UniversalTensorSquare
end
end OAI
