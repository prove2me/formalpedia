-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9727
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:55.895844+00:00
-- url     : https://prove2.me/submissions/2092a286-7f93-44dc-bdaf-581ba26aced1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,4,4,4,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
