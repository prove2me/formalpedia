-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Rep.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:07:43.316685+00:00
-- url     : https://prove2.me/submissions/f61d25e3-6ab6-4227-be78-38be234a6830

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne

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
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x y : X.G.Kf} {N N' : ℤ} (hx : Rep X x N) (hy : Rep X y N') :
    Rep X (x * y) (N + N') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨u', rfl⟩ := hy
  refine ⟨u * u', ?_⟩
  rw [zpow_add₀ (piK_ne X hfr), Units.val_mul, map_mul]
  ring
end Rep
end Formalism.MainNotions.FormalGroupSystem.Pf
