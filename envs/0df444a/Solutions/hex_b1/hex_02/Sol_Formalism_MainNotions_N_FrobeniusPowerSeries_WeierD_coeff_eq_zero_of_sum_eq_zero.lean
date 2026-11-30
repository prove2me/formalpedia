-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.coeff_eq_zero_of_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:25:17.109804+00:00
-- url     : https://prove2.me/submissions/53837320-11c9-4b41-bbb0-42d2069c0b20

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
import Theorems.hex_be.hex_81.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_coeff_poly
import Theorems.hex_52.hex_e1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_degree_poly_lt
import Theorems.hex_79.hex_dc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧} (hg : g.map (IsLocalRing.residue O) ≠ 0)
include hg
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
theorem _root_.solution (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : h X = g) :
    ∀ n, ∀ c : Fin (wd g) → O⟦X⟧, ∑ i : Fin (wd g), X ^ (i : ℕ) * h (c i) = 0 → ∀ i, coeff n (c i) = 0 := by
  have HW := IsWeierstrassDivisor.of_map_ne_zero hg
  have step : ∀ c : Fin (wd g) → O⟦X⟧, ∑ i : Fin (wd g), X ^ (i : ℕ) * h (c i) = 0 →
      (∀ i, constantCoeff (c i) = 0) ∧
        ∑ i : Fin (wd g), X ^ (i : ℕ) * h (mk fun p => coeff (p + 1) (c i)) = 0 := by
    intro c hc
    rw [sum_split h hX] at hc
    have h2 : g * (∑ i : Fin (wd g), X ^ (i : ℕ) * h (mk fun p => coeff (p + 1) (c i))) =
        ((-poly fun i => constantCoeff (c i) : Polynomial O) : O⟦X⟧) := by
      rw [Polynomial.coe_neg]
      exact eq_neg_of_add_eq_zero_right hc
    obtain ⟨hq, hr⟩ := HW.eq_zero_of_mul_eq
      (by rw [Polynomial.degree_neg]; exact degree_poly_lt (D := wd g) _) h2
    refine ⟨fun i => ?_, hq⟩
    have := congrArg (fun p => Polynomial.coeff p i) (neg_eq_zero.mp hr)
    simpa [coeff_poly] using this
  intro n
  induction n with
  | zero =>
    intro c hc i
    rw [coeff_zero_eq_constantCoeff_apply]
    exact (step c hc).1 i
  | succ n ih =>
    intro c hc i
    have := ih _ (step c hc).2 i
    rwa [coeff_mk] at this
end Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
