-- Prove2me | solution 1 for GlobalTheory.T.order_positive_along_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:35.101724+00:00
-- url     : https://prove2.me/submissions/29881914-0f7e-4ad6-9acd-5e8c3e6912b4

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibre
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibreStatement
import Theorems.hex_5e.hex_ed.Thm_GlobalTheory_SteinFibre_ord_pos_of_mem_under


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (z : X) (t : Γ(X, ⊤)),
    t ∈ GlobalTheory.SteinFibre.under z → t ≠ 0 → Order.coheight z = 1 →
      0 < Scheme.ord (algebraMap Γ(X, ⊤) X.functionField t) z := by
  first | exact @GlobalTheory.SteinFibre.ord_pos_of_mem_under | exact GlobalTheory.SteinFibre.ord_pos_of_mem_under | (intros; apply GlobalTheory.SteinFibre.ord_pos_of_mem_under <;> assumption)
end _root_.GlobalTheory.T
