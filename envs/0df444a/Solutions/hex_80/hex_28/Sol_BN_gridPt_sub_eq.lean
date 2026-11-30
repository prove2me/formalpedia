-- Prove2me | solution 1 for BN.gridPt_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:35.10168+00:00
-- url     : https://prove2.me/submissions/ab7aaa05-c429-41d0-9d33-f98b0626dc51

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

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) {k ℓ : Fin (N + 1)} (hkl : k ≤ ℓ) :
    gridPt hr a t N ℓ - gridPt hr a t N k =
      ((ℓ.val - k.val : ℕ) : ℝ) * gridDelta hr a t N := by
  unfold gridPt
  have hle : k.val ≤ ℓ.val := Fin.val_le_of_le hkl
  have hcast : (ℓ.val : ℝ) - k.val = ((ℓ.val - k.val : ℕ) : ℝ) := (Nat.cast_sub hle).symm
  calc gridXMin hr a t + (ℓ.val : ℝ) * gridDelta hr a t N -
        (gridXMin hr a t + (k.val : ℝ) * gridDelta hr a t N)
      = ((ℓ.val : ℝ) - k.val) * gridDelta hr a t N := by ring
    _ = ((ℓ.val - k.val : ℕ) : ℝ) * gridDelta hr a t N := by rw [hcast]
end BN
