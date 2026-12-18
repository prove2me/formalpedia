-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12282
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:00.362726+00:00
-- url     : https://prove2.me/submissions/c8bd3682-afe5-4219-9498-4541c0667b1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_e6.Thm_OAI_UniversalTensorSquare_sg2585
import Theorems.hex_98.hex_5e.Thm_OAI_UniversalTensorSquare_sg779

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [9,3,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2585 _root_.OAI.UniversalTensorSquare.sg779

end UniversalTensorSquare
end
end OAI
