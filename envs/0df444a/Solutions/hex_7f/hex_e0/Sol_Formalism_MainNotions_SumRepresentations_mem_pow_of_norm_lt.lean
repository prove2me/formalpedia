-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.mem_pow_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:34:56.692073+00:00
-- url     : https://prove2.me/submissions/51d2e833-de92-4ee3-9386-ea8575ba9700

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_40.hex_ac.Thm_Formalism_MainNotions_SumRepresentations_norm_le_one_of_finite
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {L : Type} [NormedField L]
    (ι : O →+* L) (hinj : Function.Injective ι) (hz : ∀ z : ℤ_[l], ‖ι (algebraMap ℤ_[l] O z)‖ ≤ 1) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖ι x‖ < ε → x ∈ IsLocalRing.maximalIdeal O ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h1 := norm_le_one_of_finite ι hz
  have hc0 : 0 < ‖ι ϖ‖ := norm_pos_iff.2 (fun h => hϖ.ne_zero (hinj (h.trans (map_zero ι).symm)))
  have hu : ∀ u : Oˣ, ‖ι u‖ = 1 := by
    intro u
    refine le_antisymm (h1 _) ?_
    have h2 : ‖ι u‖ * ‖ι (u⁻¹ : Oˣ)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    by_contra hlt
    push Not at hlt
    have h3 : ‖ι u‖ * ‖ι (u⁻¹ : Oˣ)‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) (h1 _)).trans_lt hlt
    exact absurd h2 (ne_of_lt h3)
  refine ⟨‖ι ϖ‖ ^ n, pow_pos hc0 n, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0]; exact Ideal.zero_mem _
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  rw [map_mul, norm_mul, hu, one_mul, map_pow, norm_pow] at hx
  have hkn : n ≤ k := by
    by_contra hlt
    push Not at hlt
    exact absurd hx (not_lt.2 (pow_le_pow_of_le_one hc0.le (h1 ϖ) hlt.le))
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  refine Ideal.mul_mem_left _ _ ?_
  rw [Ideal.mem_span_singleton]
  exact pow_dvd_pow _ hkn
end Formalism.MainNotions.SumRepresentations
