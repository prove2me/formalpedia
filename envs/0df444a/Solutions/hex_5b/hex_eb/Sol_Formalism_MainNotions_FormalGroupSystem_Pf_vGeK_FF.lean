-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:10:31.702179+00:00
-- url     : https://prove2.me/submissions/4ffaf698-c463-4fd4-a437-284605944936

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_2b.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frac_of_place
import Theorems.hex_c0.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mono
import Theorems.hex_1c.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mul
import Theorems.hex_45.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_ppow
import Theorems.hex_f2.hex_f6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mu_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j ≤ X.mm) (x : Fin j × Fin (X.t + 1)) :
    X.vGeK (X.FF v m j x) ((muZ X.t (X.w v) j : ℤ) : ℝ) := by
  have hfr := frac_of_place X v
  unfold Sys.FF Sys.qh
  have h1 : X.vGeK (m (x.1.val + 1)) (X.vm v (x.1.val + 1)) :=
    (hm _ (mem_Icc.2 ⟨by omega, by have := x.1.isLt; omega⟩)).1
  have h2 := vGeK_mul X hfr h1 (vGeK_ppow X hfr (((X.G.P.n' v / 2 : ℕ) : ℤ) * ((X.t : ℤ) - 2 * x.2.val)))
  refine vGeK_mono X hfr ?_ h2
  have h3 := mu_le (X.std v) (l := x.1.val + 1) (j := j) (i := x.2.val) (by omega) (by have := x.1.isLt; omega) hj
    (Nat.lt_succ_iff.1 x.2.isLt)
  have h4 : ((muZ X.t (X.w v) j : ℤ) : ℝ) ≤
      ((X.vm v (x.1.val + 1) + ((X.G.P.n' v / 2 : ℕ) : ℤ) * ((X.t : ℤ) - 2 * x.2.val) : ℤ) : ℝ) := by
    exact_mod_cast h3
  rw [Int.cast_add] at h4
  exact h4
end Formalism.MainNotions.FormalGroupSystem.Pf
