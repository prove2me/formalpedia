-- Prove2me | solution 1 for BN.isTotallyNonneg_truncatedSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:14:28.413932+00:00
-- url     : https://prove2.me/submissions/5f981b1c-8ec8-45c5-a8e7-e657a3118738

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_ac.hex_55.Thm_BN_gridK_isTotallyNonneg
import Theorems.hex_e1.hex_14.Thm_BN_gridK_tendsto

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ}
    {a : Fin r → ℝ} {t : Fin c → ℝ} (ha : Monotone a) (ht : Monotone t) :
    IsTotallyNonneg (truncatedSquare a t) := by
  intro k I J hI hJ
  cases k with
  | zero =>
    exact (det_eq_one_of_card_eq_zero
      (A := (truncatedSquare a t).submatrix I J) (Fintype.card_fin 0)) ▸
      (zero_le_one : (0 : ℝ) ≤ 1)
  | succ k =>
    have hr : 0 < r := Fin.pos_iff_nonempty.mpr ⟨I 0⟩
    have hK : ∀ n : ℕ, 0 ≤ ((gridK hr a t (n + 1)).submatrix I J).det :=
      fun n => (gridK_isTotallyNonneg hr ha ht (n + 1)) _ I J hI hJ
    have hmat : Tendsto (fun n : ℕ => (gridK hr a t (n + 1)).submatrix I J)
        atTop (nhds ((2⁻¹ : ℝ) • (truncatedSquare a t).submatrix I J)) := by
      refine (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
      simpa [submatrix_apply, Pi.smul_apply, smul_eq_mul] using
        gridK_tendsto hr a t (I i) (J j)
    have hdet :
        Tendsto (fun n : ℕ => ((gridK hr a t (n + 1)).submatrix I J).det)
          atTop (nhds (((2⁻¹ : ℝ) • (truncatedSquare a t).submatrix I J).det)) :=
      ((continuous_id (X := Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)).matrix_det.tendsto _).comp
        hmat
    have hlim : 0 ≤ ((2⁻¹ : ℝ) • (truncatedSquare a t).submatrix I J).det :=
      ge_of_tendsto hdet (Eventually.of_forall hK)
    have hpow : 0 < (2⁻¹ : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
    rw [det_smul, Fintype.card_fin] at hlim
    exact (mul_nonneg_iff_of_pos_left hpow).mp hlim
end BN
