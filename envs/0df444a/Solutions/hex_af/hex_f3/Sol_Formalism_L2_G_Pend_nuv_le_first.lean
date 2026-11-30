-- Prove2me | solution 1 for Formalism.L2.G.Pend.nuv_le_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:20.428502+00:00
-- url     : https://prove2.me/submissions/886bd7d0-e059-400e-a3fb-54e580417da8

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_3e.hex_8e.Thm_Formalism_L2_G_Pend_neg_last_le_w
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_G_Pend_nuv_nonneg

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
theorem _root_.solution (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) (i : ℕ) : X.nuv v (j + 1) s i ≤ X.nuv v (j + 1) s 1 := by
  have h11 : X.nuv v (j + 1) s 1 = X.G.P.lam0 v s 0 + X.Fl.w v (j + 1) s := by
    unfold Sys.nuv nu
    rw [if_pos ⟨le_rfl, by omega⟩]
    unfold lamI
    rw [dif_pos ⟨le_rfl, by omega⟩]
    rfl
  have hl : X.G.P.lam0 v s (Fin.last X.G.P.m) ≤ X.G.P.lam0 v s 0 := X.G.P.dom v s (Fin.zero_le _)
  have h0 := nuv_nonneg X v j s 1
  rw [h11] at h0 ⊢
  unfold Sys.nuv nu
  split_ifs with h1 h2
  · unfold lamI
    rw [dif_pos h1]
    have a := X.G.P.dom v s (Fin.zero_le (⟨i - 1, by omega⟩ : Fin (X.G.P.m + 1)))
    show X.G.P.lam0 v s ⟨i - 1, _⟩ + X.Fl.w v (j + 1) s ≤ _
    linarith
  · have := neg_last_le_w X v s (Nat.succ_le_succ (Nat.zero_le _) : 1 ≤ (i - (X.G.P.m + 2)) / (X.t + 1) + 1)
    show -X.Fl.w v _ s + X.Fl.w v (j + 1) s ≤ _
    linarith
  · exact h0
end Formalism.L2.G.Pend
