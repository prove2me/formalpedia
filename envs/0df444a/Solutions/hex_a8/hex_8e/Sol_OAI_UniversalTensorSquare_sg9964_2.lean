-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9964
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:38.978558+00:00
-- url     : https://prove2.me/submissions/365b1afb-d92a-4d4e-b7f4-a9327ce608b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_73.hex_44.Thm_OAI_UniversalTensorSquare_sg1016

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,6,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1016

end UniversalTensorSquare
end
end OAI
