-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24746
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:58.418189+00:00
-- url     : https://prove2.me/submissions/b736c38f-27ba-4721-90c3-aad61ddd6fab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_53.Thm_OAI_UniversalTensorSquare_sg8365
import Theorems.hex_ab.hex_f0.Thm_OAI_UniversalTensorSquare_sg10659

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,6,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8365 _root_.OAI.UniversalTensorSquare.sg10659

end UniversalTensorSquare
end
end OAI
