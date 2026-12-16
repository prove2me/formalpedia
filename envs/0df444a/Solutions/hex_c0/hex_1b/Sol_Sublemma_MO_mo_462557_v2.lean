-- Prove2me | solution 1 for Sublemma.MO.mo_462557_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T21:00:05.323138+00:00
-- url     : https://prove2.me/submissions/94754328-853b-4304-b692-b3933f017a7a

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_42.hex_14.Def_Sublemma_Defs_mo_462557

set_option autoImplicit false

open Sublemma.Defs.mo_462557

private def vertices : Fin 7 → Point :=
  ![(-1,-1,-1), (1/2,1/2,2), (-1,2,-1), (2,-1,2), (1/2,1/2,-1), (2,2,2), (-1,-1,-1)]

private theorem grid_thirds : ∀ x y z : Fin 2, ∃ i : Fin 6, ∃ k : Fin 4,
    pointOn vertices i ((k.val : ℚ) / 3) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  unfold pointOn vertices
  decide +kernel

theorem solution : ∃ v : Fin 7 → Point,
    v 0 = v 6 ∧
    (∀ i : Fin 6, v i.castSucc ≠ v i.succ) ∧
    (∀ i j : Fin 6, i ≠ j →
      ¬ ((v i.castSucc = v j.castSucc ∧ v i.succ = v j.succ) ∨
         (v i.castSucc = v j.succ ∧ v i.succ = v j.castSucc))) ∧
    (∀ x y z : Fin 2, ∃ i : Fin 6, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      pointOn v i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ))) := by
  refine ⟨vertices, rfl, ?_, ?_, ?_⟩
  · unfold vertices
    decide +kernel
  · unfold vertices
    decide +kernel
  · intro x y z
    obtain ⟨i,k,hk⟩ := grid_thirds x y z
    refine ⟨i, (k.val : ℚ) / 3, by positivity, ?_, hk⟩
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show k.val ≤ 1*3 by omega))
