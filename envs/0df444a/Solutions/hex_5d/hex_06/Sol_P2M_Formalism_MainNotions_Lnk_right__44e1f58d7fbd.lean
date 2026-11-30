-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Lnk_right__44e1f58d7fbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:19.697965+00:00
-- url     : https://prove2.me/submissions/e9757702-9e60-4df0-8c4b-c045dcb0a4d4

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_3d.hex_cc.Thm_Formalism_MainNotions_Lnk_frob_pow_mem
import Theorems.hex_b5.hex_85.Thm_Formalism_MainNotions_Lnk_one_le_wAt
import Theorems.hex_a6.hex_5c.Thm_Formalism_MainNotions_Lnk_term0
import Theorems.hex_73.hex_6a.Thm_Formalism_MainNotions_Lnk_wPart_eq
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_rho_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {X : G.Inst D L} {K : G.Consts} (hF : ∀ w, G.ParametersFill X K w) (hN : NumN_at L) {p : ℕ}
    (h : ZetaZeroFreeRegion.InertK D p) {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (t : D.host.TT) :
    askP D (L.aT t : ℝ) (LocalQuadraticParts.wAt D j) (D.R.tau1 (t : D.R.A)) p = L.vonMangoldtClassSum j t p := by
  have hj' := Finset.mem_Icc.mp hj
  unfold askP SizeData₂.vonMangoldtClassSum
  rw [tsum_eq_sum (s := Finset.range (Nat.log p (L.aT t).toNat + 2))]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : Odd i
    · rw [if_pos ⟨hi.pos, (frob_pow_mem D h i).2 hi⟩, if_pos hi, wPart_eq hF h hj t hi, max_comm]
    · rw [if_neg (fun hc => hi ((frob_pow_mem D h i).1 hc.2)), if_neg hi]
  · intro i hi
    by_cases hc : 1 ≤ i ∧ frob D p ^ i ∉ D.R.Psi
    · rw [if_pos hc]
      have hi' : Nat.log p (L.aT t).toNat + 2 ≤ i := by
        by_contra hcon
        exact hi (Finset.mem_range.mpr (by omega))
      have hlt : (L.aT t).toNat < p ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self h.1.one_lt _)
          (Nat.pow_le_pow_right h.1.pos (by omega))
      have := term0 L t (one_le_wAt L hN j hj'.1 hj'.2 _ (rho_mem D (t : D.R.A) hc.2)) hlt
      rwa [Nat.cast_pow] at this
    · rw [if_neg hc]
end Formalism.MainNotions.Lnk
