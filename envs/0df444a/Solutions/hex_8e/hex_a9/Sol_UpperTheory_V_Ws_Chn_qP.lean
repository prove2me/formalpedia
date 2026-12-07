-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.qP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:14:01.922243+00:00
-- url     : https://prove2.me/submissions/e1f5f1fd-ec91-4503-a99f-36e143ee5414

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {ι Γ R : Type} [Group Γ] [CommRing R] {P P' : PD ι Γ R}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution (h : P.In qQ) : P.In nP :=
  ⟨fun g i j hij hw => h.1 g i j hij fun hq => hw (by revert hq; revert i j; decide), h.2⟩
end UpperTheory.V.Ws.Chn
