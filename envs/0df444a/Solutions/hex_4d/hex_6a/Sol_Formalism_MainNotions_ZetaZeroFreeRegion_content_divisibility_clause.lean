-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.content_divisibility_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:36.59628+00:00
-- url     : https://prove2.me/submissions/078d589a-4e86-4dfb-9894-a75170884aa6

import Mathlib
import Definitions.hex_95.hex_79.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationBoundaryCriterion
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Finset
open scoped Pointwise ComplexConjugate
open Classical
namespace Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution : adm9 := by
  intro s hs hs'
  exact riemannZeta_one_sub hs hs'
end Formalism.MainNotions.ZetaZeroFreeRegion
