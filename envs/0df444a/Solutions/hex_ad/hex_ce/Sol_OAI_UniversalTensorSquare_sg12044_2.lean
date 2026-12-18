-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:03.186843+00:00
-- url     : https://prove2.me/submissions/948ea195-fa89-4611-85eb-1d6202b6931f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_a0.Thm_OAI_UniversalTensorSquare_sg814
import Theorems.hex_4d.hex_29.Thm_OAI_UniversalTensorSquare_sg2551

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,6,5,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg814 _root_.OAI.UniversalTensorSquare.sg2551

end UniversalTensorSquare
end
end OAI
