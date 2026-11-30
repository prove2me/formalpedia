-- Prove2me | solution 1 for Formalism.L2.G.Pend.blk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:14:34.624522+00:00
-- url     : https://prove2.me/submissions/dc34e823-2d2c-4e61-80aa-7ca2f9a866d3

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_d9.hex_75.Thm_Formalism_L2_G_Pend_blk_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (k1 t j i : ℕ) (h0 : NN k1 t j < i) (h2 : i ≤ NN k1 t (j + 1)) : (i - (k1 + 2)) / (t + 1) + 1 = j + 1 := by
  have h1 : k1 + 1 < i := by unfold NN at h0; omega
  have hle := blk_le k1 t j i h1 h2
  have : j ≤ (i - (k1 + 2)) / (t + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos t)]
    unfold NN at h0
    show j * (t + 1) ≤ i - (k1 + 2)
    omega
  omega
end Formalism.L2.G.Pend
