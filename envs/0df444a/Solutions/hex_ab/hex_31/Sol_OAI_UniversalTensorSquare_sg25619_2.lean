-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25619
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:47.085817+00:00
-- url     : https://prove2.me/submissions/3ce92181-0370-4267-acc6-eea1c9690826

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_13.Thm_OAI_UniversalTensorSquare_sg8500
import Theorems.hex_3f.hex_b9.Thm_OAI_UniversalTensorSquare_sg10236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8500 _root_.OAI.UniversalTensorSquare.sg10236

end UniversalTensorSquare
end
end OAI
