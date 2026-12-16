-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg911
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:22.931625+00:00
-- url     : https://prove2.me/submissions/5cc3232f-e986-4041-b190-990629b77c16

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_09.hex_4c.Thm_OAI_UniversalTensorSquare_sg53

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,2,1,1,1] [2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg53

end UniversalTensorSquare
end
end OAI
