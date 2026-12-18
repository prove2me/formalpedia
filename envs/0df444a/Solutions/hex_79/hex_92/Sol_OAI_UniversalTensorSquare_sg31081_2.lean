-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31081
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:37.467229+00:00
-- url     : https://prove2.me/submissions/571c7dc0-a877-4d98-9490-30775369f455

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_8d.hex_45.Thm_OAI_UniversalTensorSquare_sg9425

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,5,5,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8798 _root_.OAI.UniversalTensorSquare.sg9425

end UniversalTensorSquare
end
end OAI
