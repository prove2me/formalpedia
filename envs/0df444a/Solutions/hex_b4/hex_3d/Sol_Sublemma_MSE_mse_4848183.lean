-- Prove2me | solution 1 for Sublemma.MSE.mse_4848183
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:18.693276+00:00
-- url     : https://prove2.me/submissions/792e62c9-0f4c-4fa8-881e-b3811525836e

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_bf.hex_85.Def_Sublemma_Defs_mse_4848183

set_option autoImplicit false

open Sublemma.Defs.mse_4848183
open Problem

private theorem quarter_grid : ∀ x y z : Fin 3, ∃ i : Fin 12, ∃ t : Fin 5,
    pointOn i ((t.val : ℚ) / 4) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  unfold pointOn ends
  decide +kernel

theorem solution : ∀ x y z : Fin 3, ∃ i : Fin 12, ∃ t : ℚ,
    0 ≤ t ∧ t ≤ 1 ∧ pointOn i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  intro x y z
  obtain ⟨i,t,ht⟩ := quarter_grid x y z
  have hu : t.val ≤ 4 := by omega
  refine ⟨i, (t.val : ℚ) / 4, by positivity, ?_, ht⟩
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show t.val ≤ 1*4 by omega))
