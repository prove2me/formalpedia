-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_ppow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:30.226951+00:00
-- url     : https://prove2.me/submissions/cfe7e346-ef53-45ac-8814-211b25736334

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_b0.hex_cd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_zpow
import Theorems.hex_3a.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ofP
import Theorems.hex_51.hex_52.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff_of_rep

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
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) (k : ℤ) : X.vGeK ((p : X.G.Kf) ^ k) (k : ℝ) := by
  rw [vGeK_iff_of_rep X hfr (Rep.zpow X hfr (Rep.ofP X) k)]
  exact_mod_cast le_refl ((k : ℝ) * X.eO)
end Formalism.MainNotions.FormalGroupSystem.Pf
