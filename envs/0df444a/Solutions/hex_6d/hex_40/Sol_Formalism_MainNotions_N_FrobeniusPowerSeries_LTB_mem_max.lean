-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:26.646407+00:00
-- url     : https://prove2.me/submissions/b920419b-6610-4690-a6a7-3be7c8724285

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (hl : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    {x₀ : O} (hroot : (1 + x₀) ^ l = 1) : x₀ ∈ IsLocalRing.maximalIdeal O := by
  have hk : ((l : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hl
  haveI : CharP (IsLocalRing.ResidueField O) l := by
    first
    | exact (CharP.charP_iff_prime_eq_zero hp.out).2 hk
    | exact ringChar.of_eq ((hp.out.eq_one_or_self_of_dvd _ (ringChar.dvd hk)).resolve_left
        CharP.ringChar_ne_one)
  have h := congrArg (IsLocalRing.residue O) hroot
  simp only [map_pow, map_add, map_one] at h
  rw [add_pow_char, one_pow] at h
  have h2 : (IsLocalRing.residue O x₀) ^ l = 0 := by linear_combination h
  exact (IsLocalRing.residue_eq_zero_iff _).1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h2)
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
