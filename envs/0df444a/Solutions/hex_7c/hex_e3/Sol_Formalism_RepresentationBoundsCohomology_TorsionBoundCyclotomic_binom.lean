-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.binom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:35.283829+00:00
-- url     : https://prove2.me/submissions/56bfe164-b086-4e4f-be87-1f8ba5f6c8c0

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained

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
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatBinom := by
  intro ℓ hℓ b k hb hk hkl
  have hle : k ≤ ℓ ^ b := le_trans hkl.le (Nat.pow_le_pow_right hℓ.pos (by omega))
  have h := hℓ.emultiplicity_choose_prime_pow hle hk.ne'
  have hm : multiplicity ℓ k + 2 ≤ b := by
    by_contra hc
    push Not at hc
    have h1 : ℓ ^ (b - 1) ∣ k :=
      dvd_trans (pow_dvd_pow ℓ (by omega)) (pow_multiplicity_dvd ℓ k)
    exact absurd (Nat.le_of_dvd hk h1) (by omega)
  apply pow_dvd_of_le_emultiplicity
  rw [h]
  exact_mod_cast (by omega : 2 ≤ b - multiplicity ℓ k)
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
