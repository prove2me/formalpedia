-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_eq_of_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:09:50.803037+00:00
-- url     : https://prove2.me/submissions/792aef8d-bba4-4146-be47-847f342a38d3

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_11.hex_3c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_not_dvd_of_isDist
import Theorems.hex_b1.hex_c7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_eq_zero_of_forall_dvd_pow
import Theorems.hex_1e.hex_fc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_constantCoeff_residue_u_X_pow
import Theorems.hex_5e.hex_ce.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_map_phiX
import Theorems.hex_55.hex_5e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_isDist_phiX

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
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : h X = P.φ X) (f : O⟦X⟧) :
    h f = P.φ f := by
  have hpoly : ∀ p : Polynomial O, h (p : O⟦X⟧) = P.φ (p : O⟦X⟧) := by
    intro p
    have hc : h.comp (Polynomial.coeToPowerSeries.algHom O) =
        P.φ.comp (Polynomial.coeToPowerSeries.algHom O) := by
      apply Polynomial.algHom_ext
      simp [hX]
    have := congrArg (fun ψ : Polynomial O →ₐ[O] O⟦X⟧ => ψ p) hc
    simpa using this
  rw [← sub_eq_zero]
  refine ContD.eq_zero_of_forall_dvd_pow hϖ
    (ContD.not_dvd_of_isDist hϖ (P.ContD_isDist_phiX hϖ)) ?_ _ ?_
  · rw [P.ContD_map_phiX]
    exact P.constantCoeff_residue_u_X_pow
  · intro N
    have hdvd : (X : O⟦X⟧) ^ N ∣ f - (PowerSeries.trunc N f : O⟦X⟧) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [PowerSeries.coeff_trunc, hm]
    obtain ⟨r, hr⟩ := hdvd
    have hf : f = (PowerSeries.trunc N f : O⟦X⟧) + X ^ N * r := by rw [← hr]; ring
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hX, hpoly]
    exact ⟨h r - P.φ r, by ring⟩
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
