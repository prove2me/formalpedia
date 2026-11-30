-- Prove2me | solution 1 for Formalism.L2.NTheta.lamAt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:07.379136+00:00
-- url     : https://prove2.me/submissions/c35c5c2a-5b66-49d4-ac49-95344ff93a61

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Theorems.hex_33.hex_99.Thm_Formalism_L2_NTheta_lamAt_int
import Theorems.hex_ea.hex_1c.Thm_Formalism_L2_NTheta_lamAt_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.NTheta
theorem _root_.solution {R : Ranks} (h : HCParam R) (n : ℕ) (hn : n + 1 < R.r) : lamAt h (n + 1) + 1 ≤ lamAt h n := by
  obtain ⟨a, ha⟩ := lamAt_int h (n + 1)
  obtain ⟨c, hc⟩ := lamAt_int h n
  have hlt := lamAt_lt h n hn
  rw [ha, hc] at hlt ⊢
  have hac : a < c := by exact_mod_cast hlt
  have hac' : a + 1 ≤ c := by omega
  exact_mod_cast hac'
end Formalism.L2.NTheta
