-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.conical_combination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:04.033135+00:00
-- url     : https://prove2.me/submissions/6339568e-39ff-4a8b-821a-9511bfa38374

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

theorem solution {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    (s : Finset ι) (c : ι → NNReal) (J : ι → ConicalRepresentation V) :
    ∃ J' : ConicalRepresentation V,
      (∀ x, J'.value x = ∑ i ∈ s, (c i : ℝ) * (J i).value x) ∧
      J'.mass = ∑ i ∈ s, (c i : ℝ) * (J i).mass ∧
      (∀ R, (∀ i ∈ s, c i ≠ 0 → (J i).DegreeLE R) → J'.DegreeLE R) ∧
      J'.polynomial = ∑ i ∈ s, MvPolynomial.C (c i : ℝ) * (J i).polynomial := by
  refine ⟨⟨fun t => ∑ i ∈ s, c i * (J i).coefficient t⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [ConicalRepresentation.value, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
  · simp only [ConicalRepresentation.mass, NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro R hR t ht
    simp only at ht
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hc : c i ≠ 0 := fun h => hne (by simp [h])
    have hJ : (J i).coefficient t ≠ 0 := fun h => hne (by simp [h])
    exact hR i hi hc t hJ
  · simp only [ConicalRepresentation.polynomial, NNReal.coe_sum, NNReal.coe_mul, map_sum,
      map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
