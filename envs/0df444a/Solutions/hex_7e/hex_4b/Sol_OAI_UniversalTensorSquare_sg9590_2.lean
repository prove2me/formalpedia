-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9590
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:54.060356+00:00
-- url     : https://prove2.me/submissions/00fc74df-a647-4bba-b805-450acb2bd758

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_15.Thm_OAI_UniversalTensorSquare_sg3589
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,6,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3589 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI
