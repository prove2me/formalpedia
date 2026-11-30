-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.unit_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:15.610692+00:00
-- url     : https://prove2.me/submissions/28724a4e-c86a-4f6a-95f2-6ee72ce0ed13

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime]
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution {d : ℕ} (h : ¬ ℓ ∣ d) : IsUnit (d : ℤ_[ℓ]) := by
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _)
  by_contra hc
  push Not at hc
  have h1 : ‖((d : ℤ) : ℤ_[ℓ])‖ < 1 := by simpa using hc
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h1
  exact h (by exact_mod_cast h1)
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
