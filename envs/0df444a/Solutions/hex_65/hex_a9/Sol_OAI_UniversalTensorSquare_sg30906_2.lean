-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30906
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:35.864921+00:00
-- url     : https://prove2.me/submissions/a851a243-5613-41f1-8a55-af25e3bc670a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_b9.Thm_OAI_UniversalTensorSquare_sg2239
import Theorems.hex_ab.hex_e0.Thm_OAI_UniversalTensorSquare_sg15535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,5,4,3,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2239 _root_.OAI.UniversalTensorSquare.sg15535

end UniversalTensorSquare
end
end OAI
