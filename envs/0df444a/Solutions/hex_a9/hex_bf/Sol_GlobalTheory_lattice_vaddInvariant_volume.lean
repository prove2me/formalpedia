-- Prove2me | solution 1 for GlobalTheory.lattice_vaddInvariant_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:17:40.151319+00:00
-- url     : https://prove2.me/submissions/a37f1a4d-184e-4802-adc2-4b0c080bf1d9

import Mathlib
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) :
    VAddInvariantMeasure Λ (Fin g → ℂ) volume :=
  ⟨fun c s _ => by
    show volume ((fun x => (c : Fin g → ℂ) + x) ⁻¹' s) = volume s
    exact measure_preimage_add volume _ s⟩
end GlobalTheory
