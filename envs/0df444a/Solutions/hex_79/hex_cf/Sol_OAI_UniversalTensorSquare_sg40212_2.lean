-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40212
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:42.202614+00:00
-- url     : https://prove2.me/submissions/31a9cd2e-91d1-45dd-ab96-50630dd34235

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg20728
import Theorems.hex_46.hex_b5.Thm_OAI_UniversalTensorSquare_sg16317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,5,3,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20728 _root_.OAI.UniversalTensorSquare.sg16317

end UniversalTensorSquare
end
end OAI
