-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Mprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:41.134681+00:00
-- url     : https://prove2.me/submissions/956961ee-8e74-4258-830b-d2a6d8defb12

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_af.hex_f4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_Kk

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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg) (I : Finset ℕ)
    (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ I, IsUnit (u i)) (c : ℕ → O) (hc : ∀ i ∈ I, c i ≠ 0) (y k : ℕ) :
    (∑ i ∈ I, u i * C (c i) * Xg ^ i) ∈ Ideal.span {Xg ^ y, C ϖ ^ k} ↔
      ∀ i ∈ I, i < y → (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal O (c i) := by
  classical
  have hdv : ∀ i, ((k : ℕ∞) ≤ IsDiscreteValuationRing.addVal O (c i) ↔ ϖ ^ k ∣ c i) := by
    intro i
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
  have hbig : ∀ i, y ≤ i → u i * C (c i) * Xg ^ i ∈ Ideal.span {Xg ^ y, (C ϖ : O⟦X⟧) ^ k} := by
    intro i hi
    have hpow : Xg ^ i = Xg ^ y * Xg ^ (i - y) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  constructor
  · intro h i hi hiy
    rw [hdv]
    have hsplit : (∑ j ∈ I.filter (· < y), u j * C (c j) * Xg ^ j) ∈
        Ideal.span {Xg ^ y, (C ϖ : O⟦X⟧) ^ k} := by
      have heq := Finset.sum_filter_add_sum_filter_not I (· < y) (fun j => u j * C (c j) * Xg ^ j)
      have hnot : (∑ j ∈ I.filter (fun j => ¬ j < y), u j * C (c j) * Xg ^ j) ∈
          Ideal.span {Xg ^ y, (C ϖ : O⟦X⟧) ^ k} := by
        apply Ideal.sum_mem
        intro j hj
        rw [Finset.mem_filter] at hj
        exact hbig j (by omega)
      have h3 : (∑ j ∈ I.filter (· < y), u j * C (c j) * Xg ^ j) =
          (∑ j ∈ I, u j * C (c j) * Xg ^ j) - ∑ j ∈ I.filter (fun j => ¬ j < y), u j * C (c j) * Xg ^ j := by
        rw [← heq, add_sub_cancel_right]
      rw [h3]
      exact Ideal.sub_mem _ h hnot
    exact ContM_Kk hϖ hX hD (I.filter (· < y)) y (fun j hj => (Finset.mem_filter.1 hj).2) u
      (fun j hj => hu j (Finset.mem_filter.1 hj).1) k c hsplit i (Finset.mem_filter.2 ⟨hi, hiy⟩)
  · intro h
    apply Ideal.sum_mem
    intro i hi
    by_cases hiy : i < y
    · obtain ⟨e, he⟩ := (hdv i).1 (h i hi hiy)
      rw [he, map_mul, map_pow]
      have hmem : (C ϖ : O⟦X⟧) ^ k ∈ Ideal.span {Xg ^ y, (C ϖ : O⟦X⟧) ^ k} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h4 : u i * (C ϖ ^ k * C e) * Xg ^ i = C ϖ ^ k * (u i * C e * Xg ^ i) := by ring
      rw [h4]
      exact Ideal.mul_mem_right _ _ hmem
    · exact hbig i (by omega)
end Formalism.MainNotions.N.FrobeniusPowerSeries
