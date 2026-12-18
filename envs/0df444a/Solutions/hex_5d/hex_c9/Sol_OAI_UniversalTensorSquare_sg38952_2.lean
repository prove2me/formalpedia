-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38952
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:04.74568+00:00
-- url     : https://prove2.me/submissions/904a07e2-b579-4331-aa66-18bf3c4ae92d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_53.hex_29.Thm_OAI_UniversalTensorSquare_sg20852
import Theorems.hex_a6.hex_ae.Thm_OAI_UniversalTensorSquare_sg15886

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,6,6,6,5,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20852 _root_.OAI.UniversalTensorSquare.sg15886

end UniversalTensorSquare
end
end OAI
