-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1823
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:56.345041+00:00
-- url     : https://prove2.me/submissions/23d2c6d9-3da9-478f-a083-b9d5c28e5b6d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_6a.hex_8a.Thm_OAI_UniversalTensorSquare_sg562

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,1,1] [4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg562

end UniversalTensorSquare
end
end OAI
