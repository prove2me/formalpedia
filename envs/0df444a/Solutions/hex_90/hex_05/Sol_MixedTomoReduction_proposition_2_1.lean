-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:40:59.932522+00:00
-- url     : https://prove2.me/submissions/134efb11-f37b-4d62-bffb-d6083a1a4aee

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section
namespace MixedTomoReduction
open Matrix MeasureTheory MixedCloning.Optimal

lemma pt_tensor2 (d r : ℕ) (X : Op (Fin d × Fin r)) :
    partialTrace 2 (tensor2 X X) = tensor2 (traceB1 X) (traceB1 X) := by
  ext i j
  simp only [partialTrace, tensor2, traceB1, Finset.sum_mul_sum]
  rw [← (piFinTwoEquiv fun _ => Fin r).symm.sum_comp, Fintype.sum_prod_type]
  simp

lemma traceB1_herm (d r : ℕ) (X : Op (Fin d × Fin r)) (hX : X.IsHermitian) :
    (traceB1 X).IsHermitian := by
  ext i j
  simp only [traceB1, Matrix.conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.conjTranspose_apply, hX]

end MixedTomoReduction

open MixedTomoReduction Matrix MeasureTheory MixedCloning.Optimal

theorem solution (d r : ℕ) (M : Op (Word (Fin d × Fin r) 2)) (hM : M ∈ SoS (Fin d × Fin r)) :
    partialTrace 2 M ∈ SoS (Fin d) := by
  obtain ⟨N, w, X, hX, rfl⟩ := hM
  refine ⟨N, w, fun k => traceB1 (X k), fun k => ⟨(hX k).1, traceB1_herm d r _ (hX k).2⟩, ?_⟩
  ext i j
  simp only [partialTrace, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have := congrFun (congrFun (pt_tensor2 d r (X k)) i) j
  simpa only [partialTrace] using this
