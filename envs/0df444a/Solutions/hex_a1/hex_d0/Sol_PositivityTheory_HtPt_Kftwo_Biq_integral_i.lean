-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.integral_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:29:18.838057+00:00
-- url     : https://prove2.me/submissions/dee15378-87de-4eaf-8f5f-0efff6041656

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution : IsIntegral ℤ B.i :=
  ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp; linear_combination B.i_sq⟩
end PositivityTheory.HtPt.Kftwo.Biq
