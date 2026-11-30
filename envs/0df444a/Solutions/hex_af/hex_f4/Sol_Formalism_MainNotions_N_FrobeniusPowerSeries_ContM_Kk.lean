-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_Kk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:45.885378+00:00
-- url     : https://prove2.me/submissions/bc638f06-d391-4982-9a3a-c07f44d8bcc3

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_d6.hex_89.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_mem_of_unif_mul
import Theorems.hex_84.hex_c9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_dvd_coeffs_of_mem_span_distinguished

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
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg)
    (S : Finset ℕ) (y : ℕ) (hS : ∀ i ∈ S, i < y) (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ S, IsUnit (u i)) :
    ∀ (k : ℕ) (c : ℕ → O), (∑ i ∈ S, u i * C (c i) * Xg ^ i) ∈ Ideal.span {Xg ^ y, C ϖ ^ k} →
      ∀ i ∈ S, ϖ ^ k ∣ c i := by
  intro k
  induction k with
  | zero =>
    intro c _ i _
    simp
  | succ k ih =>
    intro c h i hi
    have hle : Ideal.span {Xg ^ y, C ϖ ^ (k + 1)} ≤ Ideal.span {Xg ^ y, (C ϖ : O⟦X⟧) ^ k} := by
      rw [Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hdk := ih c (hle h)
    choose! c' hc' using hdk
    have hF : (∑ i ∈ S, u i * C (c i) * Xg ^ i) = C ϖ ^ k * ∑ i ∈ S, u i * C (c' i) * Xg ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hc' j hj, map_mul, map_pow]
      ring
    rw [hF] at h
    have hXy : IsDist (Xg ^ y) := by
      show (Xg ^ y).map _ ≠ 0
      rw [map_pow]
      exact pow_ne_zero _ hX
    have h1 := ContM_mem_of_unif_mul hϖ hXy k h
    obtain ⟨e, he⟩ := dvd_coeffs_of_mem_span_distinguished hϖ hX hD S y hS u hu c' h1 i hi
    rw [hc' i hi, he]
    exact ⟨e, by ring⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries
