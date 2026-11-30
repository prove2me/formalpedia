-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.dvd_pow_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:57:16.356097+00:00
-- url     : https://prove2.me/submissions/ff9bd1eb-e973-46e8-9543-496a0a30e8f6

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
  {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution {c : ℤ_[ℓ]} (hc : c ≠ 0) {v : ℕ} (hv : c.valuation = v) :
    c ∣ (ℓ : ℤ_[ℓ]) ^ v := by
  have h := PadicInt.unitCoeff_spec hc
  rw [hv] at h
  refine ⟨↑(PadicInt.unitCoeff hc)⁻¹, ?_⟩
  calc (ℓ : ℤ_[ℓ]) ^ v
      = ((PadicInt.unitCoeff hc : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ v) * ↑(PadicInt.unitCoeff hc)⁻¹ := by
        rw [mul_comm (PadicInt.unitCoeff hc : ℤ_[ℓ]), mul_assoc, Units.mul_inv, mul_one]
    _ = c * ↑(PadicInt.unitCoeff hc)⁻¹ := by rw [← h]
end Formalism.RepresentationBoundsCohomology.N2
