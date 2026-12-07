-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Key.Chi.eJ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:32.752169+00:00
-- url     : https://prove2.me/submissions/9264f39e-fc3f-4e13-baca-9d75b4924688

import Definitions.hex_7a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenBase
import Definitions.hex_68.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
theorem solution (j i l : Fin g) : eJ j i l = if j = i ∧ j = l then 1 else 0 := by 
  rfl
