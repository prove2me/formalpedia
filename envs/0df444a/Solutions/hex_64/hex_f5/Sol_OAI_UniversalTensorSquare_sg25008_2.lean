-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:26.226102+00:00
-- url     : https://prove2.me/submissions/9b0423f6-179d-4735-8b84-3e67af5e9f9e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_67.hex_34.Thm_OAI_UniversalTensorSquare_sg7781
import Theorems.hex_f6.hex_fd.Thm_OAI_UniversalTensorSquare_sg11252

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,6,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7781 _root_.OAI.UniversalTensorSquare.sg11252

end UniversalTensorSquare
end
end OAI
