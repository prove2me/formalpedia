-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.eq_one_of_dvd_two_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:24.278395+00:00
-- url     : https://prove2.me/submissions/78277a03-989c-40d1-b450-19638278f2c0

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution {G : Type} [Group G] {β : G} {g₁ g₂ a b : ℕ}
    (hg₁ : g₁.Prime) (hg₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (ha : orderOf β ∣ g₁ ^ a) (hb : orderOf β ∣ g₂ ^ b) : β = 1 := by
  have hcop : Nat.Coprime (g₁ ^ a) (g₂ ^ b) := Nat.coprime_pow_primes a b hg₁ hg₂ hne
  have h1 : orderOf β = 1 := Nat.eq_one_of_dvd_coprimes hcop ha hb
  exact orderOf_eq_one_iff.mp h1
end Formalism.L2.SG.LemmaN
