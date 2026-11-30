-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.genM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:02:25.01441+00:00
-- url     : https://prove2.me/submissions/19973c96-b373-48a8-8311-635ba216f356

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
import Theorems.hex_11.hex_dd.Thm_Formalism_WindowSums_valuation_zpow_sub_one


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
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatGenM := by
  intro ℓ _ u s H0 hs h2 hu
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨_, hval⟩ := Formalism.WindowSums.valuation_zpow_sub_one ℓ u s hs h2 hu ((ℓ ^ (s + n0 ℓ H0 + 1) : ℕ) : ℤ)
    (by exact_mod_cast pow_ne_zero _ hℓ.ne_zero)
  refine ⟨?_, by unfold mOf; omega, by unfold mOf; omega, by unfold mOf; omega⟩
  rw [zpow_natCast] at hval
  rw [hval]
  have hv : padicValInt ℓ ((ℓ ^ (s + n0 ℓ H0 + 1) : ℕ) : ℤ) = s + n0 ℓ H0 + 1 := by
    rw [padicValInt.of_nat, padicValNat.prime_pow]
  rw [hv]
  unfold mOf
  ring
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
