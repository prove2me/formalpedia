-- Prove2me | solution 1 for Formalism.NOK.padicInt_dvd_pow_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:47.755122+00:00
-- url     : https://prove2.me/submissions/19887735-9248-4da9-8951-321879f87c08

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open Polynomial
namespace Formalism.NOK
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {x : ℤ_[ℓ]} (hx : x ≠ 0) :
    x ∣ (ℓ : ℤ_[ℓ]) ^ x.valuation := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[ℓ]ˣ, x = (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ x.valuation :=
    ⟨_, PadicInt.unitCoeff_spec hx⟩
  refine ⟨((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]), ?_⟩
  calc (ℓ : ℤ_[ℓ]) ^ x.valuation
      = ((u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ x.valuation) * ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
        rw [mul_comm (u : ℤ_[ℓ]), mul_assoc, Units.mul_inv, mul_one]
    _ = x * ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by rw [← hu]
end Formalism.NOK
