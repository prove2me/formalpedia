-- Prove2me | solution 1 for Formalism.L2.G.Pend.nuv_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:16:00.427692+00:00
-- url     : https://prove2.me/submissions/fa614b20-d77e-4182-987f-e385f502c525

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_e7.hex_f6.Thm_Formalism_L2_G_Pend_w_le
import Theorems.hex_d9.hex_75.Thm_Formalism_L2_G_Pend_blk_le
import Theorems.hex_3e.hex_8e.Thm_Formalism_L2_G_Pend_neg_last_le_w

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
theorem _root_.solution (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) (i : ℕ) : 0 ≤ X.nuv v (j + 1) s i := by
  unfold Sys.nuv nu
  split_ifs with h1 h2
  · unfold lamI
    rw [dif_pos h1]
    have a := X.G.P.dom v s (Fin.le_last (⟨i - 1, by omega⟩ : Fin (X.G.P.m + 1)))
    have b := neg_last_le_w X v s (Nat.succ_le_succ (Nat.zero_le j) : 1 ≤ j + 1)
    show 0 ≤ X.G.P.lam0 v s ⟨i - 1, _⟩ + X.Fl.w v (j + 1) s
    linarith
  · have := w_le X v s (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (i - (X.G.P.m + 2)) / (X.t + 1) + 1)
      (blk_le X.G.P.m X.t j i h2.1 h2.2)
    show 0 ≤ -X.Fl.w v _ s + X.Fl.w v (j + 1) s
    linarith
  · exact le_rfl
end Formalism.L2.G.Pend
