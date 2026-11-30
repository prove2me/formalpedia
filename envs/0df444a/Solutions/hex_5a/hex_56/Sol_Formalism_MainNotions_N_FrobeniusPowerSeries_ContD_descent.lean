-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:38.932332+00:00
-- url     : https://prove2.me/submissions/0e4be7ad-fd30-424e-b1eb-1c4d589eab73

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_de.hex_9c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_dvd_iff_map_eq_zero
import Theorems.hex_42.hex_31.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_eq_zero_of_forall_pow_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (S : O⟦X⟧ → Prop)
    (h0 : ∀ F, S F → F.map (IsLocalRing.residue O) = 0)
    (h1 : ∀ F, S (C ϖ * F) → S F) (F : O⟦X⟧) (hF : S F) : F = 0 := by
  suffices key : ∀ n : ℕ, ∀ G, S G → C ϖ ^ n ∣ G from
    ContD.eq_zero_of_forall_pow_dvd hϖ F (fun n => key n F hF)
  intro n
  induction n with
  | zero => intro G _; simp
  | succ n ih =>
    intro G hG
    obtain ⟨G', rfl⟩ := (ContD.dvd_iff_map_eq_zero hϖ G).2 (h0 G hG)
    obtain ⟨Q, hQ⟩ := ih G' (h1 G' hG)
    exact ⟨Q, by rw [hQ, pow_succ]; ring⟩
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
