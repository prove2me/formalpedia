-- Prove2me | solution 1 for Formalism.ExponentWindows.mem_of_mul_mem_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:43:38.466449+00:00
-- url     : https://prove2.me/submissions/309d822a-151d-472d-b990-530dfa6c53dc

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {d : ℕ} {p P x : PowerSeries O}
    (hp : UnitDist ϖ d p) (K : ℕ) (hc : CoprimeRat ϖ P (p ^ K))
    (h : x * P ∈ Ideal.span {p ^ K}) : x ∈ Ideal.span {p ^ K} := by
  obtain ⟨N, a, a', he⟩ := hc
  apply mem_span_pow_of_uniformizer_mul O ϖ hϖ d p hp K N x
  have e : PowerSeries.C (ϖ ^ N) * x = a * (x * P) + (a' * x) * p ^ K := by rw [← he]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
end Formalism.ExponentWindows
