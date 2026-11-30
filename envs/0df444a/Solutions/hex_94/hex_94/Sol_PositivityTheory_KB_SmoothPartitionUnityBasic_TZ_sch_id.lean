-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:59.799443+00:00
-- url     : https://prove2.me/submissions/3f8bcff4-0098-4b79-9935-3d4188e47113

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_2a.hex_6f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sym_of_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (hs : G.IsHermitian) (ha : G 0 0 ≠ 0) (y0 : ℝ) (y : Fin d → ℝ) :
    (Fin.cons y0 y : Fin (d + 1) → ℝ) ⬝ᵥ (G *ᵥ Fin.cons y0 y) =
      G 0 0 * (y0 + (∑ j, G 0 j.succ * y j) / G 0 0) ^ 2 + y ⬝ᵥ (sch G *ᵥ y) := by
  have hL : (Fin.cons y0 y : Fin (d + 1) → ℝ) ⬝ᵥ (G *ᵥ Fin.cons y0 y) =
      y0 * (G 0 0 * y0) + y0 * (∑ j, G 0 j.succ * y j) + (∑ i, y i * G i.succ 0) * y0 +
        ∑ i, y i * ∑ j, G i.succ j.succ * y j := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    ring
  have e1 : ∑ i, y i * G i.succ 0 = ∑ j, G 0 j.succ * y j :=
    Finset.sum_congr rfl fun i _ => by rw [sym_of_herm G hs 0 i.succ, mul_comm]
  have h3 : ∀ i : Fin d, ∑ j, (G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0) * y j =
      ∑ j, G i.succ j.succ * y j - G i.succ 0 / G 0 0 * ∑ j, G 0 j.succ * y j := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : y ⬝ᵥ (sch G *ᵥ y) = ∑ i, y i * ∑ j, G i.succ j.succ * y j -
      (∑ j, G 0 j.succ * y j) ^ 2 / G 0 0 := by
    calc y ⬝ᵥ (sch G *ᵥ y)
        = ∑ i, y i * (∑ j, G i.succ j.succ * y j - G i.succ 0 / G 0 0 * ∑ j, G 0 j.succ * y j) := by
          simp only [dotProduct, mulVec, sch, of_apply, h3]
      _ = ∑ i, y i * ∑ j, G i.succ j.succ * y j -
            (∑ i, y i * G i.succ 0) * ((∑ j, G 0 j.succ * y j) / G 0 0) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [e1]; ring
  rw [hL, e1, e2]
  field_simp
  ring
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
