-- Prove2me | solution 1 for Formalism.L2.G.Pend.succ_mul_succ_sub_one_div_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:58.481163+00:00
-- url     : https://prove2.me/submissions/f3d1b489-2171-4b1f-afbd-37ee83e41d8b

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (j t : ℕ) : ((j + 1) * (t + 1) - 1) / (t + 1) = j :=
  Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega) (by
    have : 0 < (j + 1) * (t + 1) := by positivity
    omega)
end Formalism.L2.G.Pend
