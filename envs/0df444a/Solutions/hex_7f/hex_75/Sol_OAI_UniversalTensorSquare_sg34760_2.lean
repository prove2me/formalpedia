-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34760
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:43.252516+00:00
-- url     : https://prove2.me/submissions/c086160b-3ba4-4d7c-aeb0-d6e9df18b632

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_7a.hex_ce.Thm_OAI_UniversalTensorSquare_sg17320

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,6,5,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17320

end UniversalTensorSquare
end
end OAI
