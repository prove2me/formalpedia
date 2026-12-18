-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18141
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.613507+00:00
-- url     : https://prove2.me/submissions/8f70d4bd-7cec-4544-acea-6686c12bf659

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_fe.Thm_OAI_UniversalTensorSquare_sg3540
import Theorems.hex_c7.hex_03.Thm_OAI_UniversalTensorSquare_sg4321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,6,6,5,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3540 _root_.OAI.UniversalTensorSquare.sg4321

end UniversalTensorSquare
end
end OAI
