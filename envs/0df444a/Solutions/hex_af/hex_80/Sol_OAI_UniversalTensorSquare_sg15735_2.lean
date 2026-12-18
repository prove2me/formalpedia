-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15735
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.127544+00:00
-- url     : https://prove2.me/submissions/b55f0976-64bd-4aa2-880e-d0a1290f6330

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_71.Thm_OAI_UniversalTensorSquare_sg4120
import Theorems.hex_aa.hex_d0.Thm_OAI_UniversalTensorSquare_sg3704

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,6,5,5,5,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4120 _root_.OAI.UniversalTensorSquare.sg3704

end UniversalTensorSquare
end
end OAI
