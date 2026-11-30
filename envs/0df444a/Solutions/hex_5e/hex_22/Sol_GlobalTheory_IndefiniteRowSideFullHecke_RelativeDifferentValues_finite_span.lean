-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:50.627955+00:00
-- url     : https://prove2.me/submissions/2d3dec89-5421-41e1-9e18-f22ad0b395f8

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_finite_of_ne_bot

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
    {p : ℕ} (hp : p.Prime) : FiniteMultiplicity P.asIdeal (Ideal.span {(p : 𝓞 E)}) :=
  finite_of_ne_bot P (by simpa using hp.ne_zero)
end GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
