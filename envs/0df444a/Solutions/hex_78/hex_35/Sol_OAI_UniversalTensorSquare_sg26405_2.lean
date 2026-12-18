-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26405
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:09.033354+00:00
-- url     : https://prove2.me/submissions/208728fe-0017-4345-a0e0-a57593b11ec5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_5a.hex_d9.Thm_OAI_UniversalTensorSquare_sg10222

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,4,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10222

end UniversalTensorSquare
end
end OAI
