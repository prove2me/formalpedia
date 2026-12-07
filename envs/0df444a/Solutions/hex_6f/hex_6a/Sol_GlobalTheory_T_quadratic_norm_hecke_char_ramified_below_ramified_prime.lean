-- Prove2me | solution 1 for GlobalTheory.T.quadratic_norm_hecke_char_ramified_below_ramified_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:59.611402+00:00
-- url     : https://prove2.me/submissions/579e2800-0c47-4251-bb0a-421305642337

import Mathlib
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
import Mathlib
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrimeStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_26.hex_a6.Thm_GlobalTheory_QuadNormRam_not_unrAt_of_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host UpperTheory.V.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M], Module.finrank K M = 2 → ∀ η : HChar K, IsNormChar M η → ∀ w : HeightOneSpectrum (𝓞 M), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal → ¬ η.UnrAt (w.under (𝓞 K)) := by
  first | exact @GlobalTheory.QuadNormRam.not_unrAt_of_ramified | exact GlobalTheory.QuadNormRam.not_unrAt_of_ramified | (intros; apply GlobalTheory.QuadNormRam.not_unrAt_of_ramified <;> assumption)
end _root_.GlobalTheory.T
