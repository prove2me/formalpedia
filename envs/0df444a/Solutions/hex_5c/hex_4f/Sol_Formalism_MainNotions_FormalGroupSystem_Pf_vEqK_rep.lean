-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vEqK.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:23:55.086226+00:00
-- url     : https://prove2.me/submissions/911f76a8-fa08-43a2-9277-34469087922a

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_25.hex_f5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exists_rep
import Theorems.hex_ba.hex_12.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_iff_of_rep
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
namespace vEqK
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {g : ℝ} (h : X.vEqK x g) :
    ∃ N : ℤ, Rep X x N ∧ 0 < X.eO ∧ g * (X.eO : ℝ) = N := by
  obtain ⟨N, hN⟩ := exists_rep X hfr (vEqK.ne_zero X h)
  exact ⟨N, hN, (vEqK_iff_of_rep X hfr hN g).1 h⟩
end vEqK
end Formalism.MainNotions.FormalGroupSystem.Pf
