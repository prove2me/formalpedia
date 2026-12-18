-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12509
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:32.988727+00:00
-- url     : https://prove2.me/submissions/bf9d639a-70d0-4368-9862-0cf74ec1a215

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_f9.Thm_OAI_UniversalTensorSquare_sg2407
import Theorems.hex_a9.hex_08.Thm_OAI_UniversalTensorSquare_sg1891

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,2,1,1,1,1,1,1,1,1,1,1] [5,5,5,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2407 _root_.OAI.UniversalTensorSquare.sg1891

end UniversalTensorSquare
end
end OAI
