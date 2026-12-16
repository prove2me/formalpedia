-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2132
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:37.363641+00:00
-- url     : https://prove2.me/submissions/2b529d3b-e519-4908-bc3d-bb917d725101

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,1,1,1,1,1] [5,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
