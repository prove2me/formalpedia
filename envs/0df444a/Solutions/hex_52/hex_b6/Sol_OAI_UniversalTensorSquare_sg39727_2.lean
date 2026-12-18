-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39727
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:48.008663+00:00
-- url     : https://prove2.me/submissions/e224fcac-8053-4a08-aff0-91e66136bdd5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_2e.hex_f0.Thm_OAI_UniversalTensorSquare_sg17542

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,7,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17542

end UniversalTensorSquare
end
end OAI
