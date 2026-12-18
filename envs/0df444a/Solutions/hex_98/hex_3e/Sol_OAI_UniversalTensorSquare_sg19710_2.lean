-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19710
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:47.466328+00:00
-- url     : https://prove2.me/submissions/602dbb05-7bbf-4170-8375-c3d9b93c8cc2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_68.Thm_OAI_UniversalTensorSquare_sg3309
import Theorems.hex_a0.hex_40.Thm_OAI_UniversalTensorSquare_sg4428

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [8,7,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3309 _root_.OAI.UniversalTensorSquare.sg4428

end UniversalTensorSquare
end
end OAI
