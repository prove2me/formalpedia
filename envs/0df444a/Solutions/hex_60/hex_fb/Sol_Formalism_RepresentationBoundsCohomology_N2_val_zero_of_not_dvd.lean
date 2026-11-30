-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.val_zero_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:35:29.060669+00:00
-- url     : https://prove2.me/submissions/ae804d18-b84d-450e-90e7-7688f0392a94

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds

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
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]} (h : ¬ (ℓ : ℤ_[ℓ]) ∣ x) :
    x ≠ 0 ∧ x.valuation = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (dvd_zero _)
  refine ⟨hx0, ?_⟩
  by_contra hv
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hv
  apply h
  rw [PadicInt.unitCoeff_spec hx0, hw, pow_succ]
  exact Dvd.intro_left ((PadicInt.unitCoeff hx0 : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ w) (by ring)
end Formalism.RepresentationBoundsCohomology.N2
