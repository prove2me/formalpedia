-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11951
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:46.758485+00:00
-- url     : https://prove2.me/submissions/c1d2c771-0bc2-4968-90d7-fb2e6cc1c6de

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_e6.Thm_OAI_UniversalTensorSquare_sg816
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg816 _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
