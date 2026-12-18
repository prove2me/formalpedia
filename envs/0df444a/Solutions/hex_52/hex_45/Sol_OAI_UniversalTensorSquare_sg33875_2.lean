-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33875
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:52.76093+00:00
-- url     : https://prove2.me/submissions/40ce9556-6b56-4dc4-9bdd-b9099487b93f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_eb.hex_f3.Thm_OAI_UniversalTensorSquare_sg19743

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18911 _root_.OAI.UniversalTensorSquare.sg19743

end UniversalTensorSquare
end
end OAI
