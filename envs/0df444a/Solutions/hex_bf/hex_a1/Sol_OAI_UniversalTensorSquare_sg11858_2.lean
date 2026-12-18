-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11858
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:45.275191+00:00
-- url     : https://prove2.me/submissions/029c9a8f-9963-4691-8b3d-62d4b7c906ac

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_d2.hex_b4.Thm_OAI_UniversalTensorSquare_sg2548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [5,5,4,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg809 _root_.OAI.UniversalTensorSquare.sg2548

end UniversalTensorSquare
end
end OAI
