-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:09.790822+00:00
-- url     : https://prove2.me/submissions/ebb0a4ff-8a28-4443-b7f9-d673314d2708

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_56.hex_e1.Thm_OAI_UniversalTensorSquare_sg15936

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,6,4,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15936

end UniversalTensorSquare
end
end OAI
