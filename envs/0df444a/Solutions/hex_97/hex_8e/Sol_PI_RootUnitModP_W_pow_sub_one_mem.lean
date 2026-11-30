-- Prove2me | solution 1 for PI.RootUnitModP.W.pow_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:18.675814+00:00
-- url     : https://prove2.me/submissions/4bac5b46-83f0-4a84-921f-08b7cb8e1cdd

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain
namespace PI.RootUnitModP.W
theorem _root_.solution {R : Type*} [CommRing R] (P : Ideal R) {ζ : R} (h : ζ - 1 ∈ P) (k : ℕ) :
    ζ ^ k - 1 ∈ P := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ζ 1 k
  rw [one_pow] at hc
  rw [hc]
  exact P.mul_mem_right c h
end PI.RootUnitModP.W
