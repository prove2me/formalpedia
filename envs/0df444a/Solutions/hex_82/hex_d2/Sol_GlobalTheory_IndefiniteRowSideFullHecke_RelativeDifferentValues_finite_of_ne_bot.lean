-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:04.581456+00:00
-- url     : https://prove2.me/submissions/7c9d9c60-1a03-4758-87b9-13f68260091d

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
namespace GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) : FiniteMultiplicity P.asIdeal I :=
  FiniteMultiplicity.of_prime_left P.prime hI
end GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
