-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.subst_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:15.091322+00:00
-- url     : https://prove2.me/submissions/05c922ce-9f2e-4ae0-9682-7a8998229754

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Theorems.hex_fa.hex_78.Thm_DualFramesAlt_EigenUniformiser_subst_substInv_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution {g h : PowerSeries O}
    (e : PowerSeries.subst p g = PowerSeries.subst p h) : g = h :=
  calc g = PowerSeries.subst (substInvOfIsUnit p hp1) (PowerSeries.subst p g) :=
        (subst_substInv_subst hp0 hp1 g).symm
    _ = PowerSeries.subst (substInvOfIsUnit p hp1) (PowerSeries.subst p h) := by rw [e]
    _ = h := subst_substInv_subst hp0 hp1 h
end DualFramesAlt.EigenUniformiser
