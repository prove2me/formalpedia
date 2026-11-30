-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:27.764861+00:00
-- url     : https://prove2.me/submissions/1e2ed1be-b483-47fd-a3fb-e4e74b102e36

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_ba.hex_12.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_iff_of_rep
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x y : X.G.Kf} {g h : ℝ} (hx : X.vEqK x g)
    (hy : X.vEqK y h) : X.vEqK (x * y) (g + h) := by
  obtain ⟨N, hN, he, hg⟩ := vEqK.rep X hfr hx
  obtain ⟨N', hN', -, hh⟩ := vEqK.rep X hfr hy
  rw [vEqK_iff_of_rep X hfr (Rep.mul X hfr hN hN')]
  refine ⟨he, ?_⟩
  push_cast
  rw [add_mul, hg, hh]
end Formalism.MainNotions.FormalGroupSystem.Pf
