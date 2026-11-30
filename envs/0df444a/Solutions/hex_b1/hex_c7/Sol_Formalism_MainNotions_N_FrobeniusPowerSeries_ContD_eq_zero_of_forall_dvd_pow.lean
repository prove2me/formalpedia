-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_dvd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:26.332427+00:00
-- url     : https://prove2.me/submissions/9068c79a-c7ec-4316-bfda-2c46a9611e13

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_5a.hex_56.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_descent
import Theorems.hex_29.hex_a0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_dvd_of_dvd_C_mul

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
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {g : O⟦X⟧} (hg : ¬ C ϖ ∣ g)
    (hg0 : constantCoeff (g.map (IsLocalRing.residue O)) = 0) (F : O⟦X⟧)
    (hF : ∀ N : ℕ, g ^ N ∣ F) : F = 0 := by
  refine ContD.descent hϖ (fun F => ∀ N : ℕ, g ^ N ∣ F) ?_ ?_ F hF
  · intro F hF'
    have hX : (X : (IsLocalRing.ResidueField O)⟦X⟧) ∣ g.map (IsLocalRing.residue O) :=
      PowerSeries.X_dvd_iff.2 hg0
    ext n
    have h1 : (X : (IsLocalRing.ResidueField O)⟦X⟧) ^ (n + 1) ∣ F.map (IsLocalRing.residue O) := by
      obtain ⟨Q, hQ⟩ := hF' (n + 1)
      refine dvd_trans (pow_dvd_pow_of_dvd hX _) ⟨Q.map (IsLocalRing.residue O), ?_⟩
      rw [hQ, map_mul, map_pow]
    rw [map_zero]
    exact PowerSeries.X_pow_dvd_iff.1 h1 n (Nat.lt_succ_self n)
  · intro F hF' N
    exact ContD.dvd_of_dvd_C_mul hϖ hg N F (hF' N)
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
