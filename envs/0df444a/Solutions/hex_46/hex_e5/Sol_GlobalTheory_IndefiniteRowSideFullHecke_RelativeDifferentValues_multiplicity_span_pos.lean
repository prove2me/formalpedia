-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.multiplicity_span_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:06.627408+00:00
-- url     : https://prove2.me/submissions/51d772a5-b292-47be-940c-9e4e0ccf1e4b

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
    {p : ℕ} (h : (p : 𝓞 E) ∈ P.asIdeal) :
    0 < multiplicity P.asIdeal (Ideal.span {(p : 𝓞 E)}) :=
  multiplicity_pos_of_dvd (Ideal.dvd_span_singleton.mpr h)
end GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
