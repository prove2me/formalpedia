-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39494
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:14.344194+00:00
-- url     : https://prove2.me/submissions/07df5d75-c359-44f7-a936-5bd092de425b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_ee.hex_83.Thm_OAI_UniversalTensorSquare_sg18074

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,7,5,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18074

end UniversalTensorSquare
end
end OAI
