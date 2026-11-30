-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Rep.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:00:38.61841+00:00
-- url     : https://prove2.me/submissions/3d09d4e9-a553-4f29-8d25-8e3efce5a338

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace Rep
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {N : ℤ} (h : Rep X x N) : x ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  exact mul_ne_zero (zpow_ne_zero _ (piK_ne X hfr)) (u.isUnit.map (algebraMap X.G.O X.G.Kf)).ne_zero
end Rep
end Formalism.MainNotions.FormalGroupSystem.Pf
