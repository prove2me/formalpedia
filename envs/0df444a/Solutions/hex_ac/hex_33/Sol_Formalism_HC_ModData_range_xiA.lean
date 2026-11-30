-- Prove2me | solution 1 for Formalism.HC.ModData.range_xiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:42:23.390253+00:00
-- url     : https://prove2.me/submissions/9dd14e73-5fbd-48cc-abdb-088c084b6be6

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_fb.hex_3e.Thm_Formalism_HC_ModData_xiA_toA
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_8e.hex_7e.Thm_Formalism_HC_EvenData_xiA_toA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
namespace Formalism.HC.ModData
theorem _root_.solution : D.xiA.range = D.ξ.range := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨u, rfl⟩ := D.toA_surj a
    exact ⟨u, (D.xiA_toA u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨D.toA u, D.xiA_toA u⟩
end Formalism.HC.ModData
