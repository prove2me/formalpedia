-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.quad_form_mod4_add
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:44.713578+00:00
-- url     : https://prove2.me/submissions/5fedc8b0-21e4-4e3d-ab26-92438212484e

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
namespace QuantumOnePCA369.PauliPCA.Q4aux
open QuantumOnePCA369.PauliPCA
abbrev L (b : ZMod 2) : ZMod 4 := (b.val : ZMod 4)
lemma L_add (a b : ZMod 2) : L (a + b) = L a + L b - 2 * L a * L b := by
  revert a b; decide
theorem quad4_add {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (hA : A.IsSymm) (x y : Bits m) :
    quad4 A (x + y) = quad4 A x + quad4 A y +
      2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4) := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  unfold quad4
  simp only [Pi.add_apply]
  change ∑ i, ∑ j, L (x i + y i) * L (A i j) * L (x j + y j) =
    ∑ i, ∑ j, L (x i) * L (A i j) * L (x j) + ∑ i, ∑ j, L (y i) * L (A i j) * L (y j) +
      2 * ∑ i, ∑ j, L (x i) * L (A i j) * L (y j)
  simp only [L_add]
  have h4 : (4 : ZMod 4) = 0 := by decide
  have expand : ∀ i j, (L (x i) + L (y i) - 2 * L (x i) * L (y i)) * L (A i j) *
      (L (x j) + L (y j) - 2 * L (x j) * L (y j)) =
      L (x i) * L (A i j) * L (x j) + L (y i) * L (A i j) * L (y j) +
        (L (x i) * L (A i j) * L (y j) + L (y i) * L (A i j) * L (x j)) -
        2 * (L (x i) * L (y i) * L (A i j) * (L (x j) + L (y j)) +
          (L (x i) + L (y i)) * L (A i j) * (L (x j) * L (y j))) +
        4 * (L (x i) * L (y i) * L (A i j) * L (x j) * L (y j)) := by
    intro i j; ring
  simp only [expand, h4, zero_mul, add_zero]
  have S1 : ∑ i, ∑ j, L (y i) * L (A i j) * L (x j) = ∑ i, ∑ j, L (x i) * L (A i j) * L (y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsym]; ring
  have S2 : ∑ i, ∑ j, (L (x i) + L (y i)) * L (A i j) * (L (x j) * L (y j)) =
      ∑ i, ∑ j, L (x i) * L (y i) * L (A i j) * (L (x j) + L (y j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsym]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [S1, S2]
  have h4' : ∀ t : ZMod 4, 2 * (t + t) = 0 := by decide
  have : ∀ t : ZMod 4, 2 * t + 2 * t = 0 := by
    intro t; rw [← mul_add]; exact h4' t
  linear_combination (-1 : ZMod 4) * this (∑ i, ∑ j, L (x i) * L (y i) * L (A i j) * (L (x j) + L (y j)))
end QuantumOnePCA369.PauliPCA.Q4aux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)), A.IsSymm → ∀ x y : Bits m,
      quad4 A (x + y) = quad4 A x + quad4 A y +
        2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4) := by
  intro m A hA x y
  exact QuantumOnePCA369.PauliPCA.Q4aux.quad4_add A hA x y
