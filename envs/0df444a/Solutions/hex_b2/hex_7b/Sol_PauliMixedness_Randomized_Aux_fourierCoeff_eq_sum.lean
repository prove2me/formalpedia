-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.fourierCoeff_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:36.076276+00:00
-- url     : https://prove2.me/submissions/ee3aa4e4-6dc9-4742-a4c9-c1513b0e515f

import Definitions.hex_98.hex_04.Def_PauliMixedness_Randomized_CubeFourier

namespace PMAux.KC
open PauliMixedness.Randomized

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  unfold sign
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma sign_sum {N : ℕ} (S : Finset (Fin N)) (x : Cube N) :
    sign (∑ j ∈ S, x j) = ∏ j ∈ S, sign (x j) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add, ih]

lemma neg_one_pow_dot {N : ℕ} (S : Finset (Fin N)) (x : Cube N) :
    (-1 : ℝ) ^ (subsetVector S ⬝ᵥ x).val = chi S x := by
  have h : ∀ v : ZMod 2, (-1 : ℝ) ^ v.val = sign v := fun v => rfl
  rw [h]
  unfold dotProduct chi subsetVector
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), (if j ∈ S then (1 : ZMod 2) else 0) * x j = 0 := by
    apply Finset.sum_eq_zero; intro j hj; simp at hj; simp [hj]
  rw [h2, add_zero]
  have h3 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ S), (if j ∈ S then (1 : ZMod 2) else 0) * x j =
      ∑ j ∈ S, x j := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl; intro j hj; simp [hj]
  rw [h3, sign_sum]

end PMAux.KC

open PauliMixedness.Randomized in
theorem solution (N : ℕ) (p : PMF (Cube N)) (S : Finset (Fin N)) :
    PauliMixedness.Randomized.fourierCoeff p S = ∑ x : Cube N, mass p x * chi S x := by
  unfold PauliMixedness.Randomized.fourierCoeff QAlgorithms.boolFourier
  simp_rw [PMAux.KC.neg_one_pow_dot]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  have : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp
