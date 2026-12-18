-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41645
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:37.108163+00:00
-- url     : https://prove2.me/submissions/d0ad3ed5-4316-4bc3-84a2-8eea85ca7008

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_ba.hex_20.Thm_OAI_UniversalTensorSquare_sg18093

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,7,7,7,7,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18093

end UniversalTensorSquare
end
end OAI
