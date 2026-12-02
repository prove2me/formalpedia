-- Prove2me | solution 1 for MindUploadTheory.parity_observations_identify_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:42:03.545992+00:00
-- url     : https://prove2.me/submissions/9c04b941-5236-4031-8363-03aa7ea8772d

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

-- Keep the statement elaborated with the same (CommRing-based) instances as the target;
-- the field structure on `ZMod 2` is supplied locally inside the proof.
attribute [-instance] ZMod.instField

theorem solution (k r : Nat) (m : Fin r → Fin k → ZMod 2) :
    Function.Injective (fun s : Fin k → ZMod 2 => fun j : Fin r => ∑ i, m j i * s i) ↔
      Submodule.span (ZMod 2) (Set.range m) = ⊤ := by
  let _ : Field (ZMod 2) := ZMod.instField 2
  -- The observation map is `A.mulVecLin` for the matrix `A` whose rows are `m j`.
  let A : Matrix (Fin r) (Fin k) (ZMod 2) := Matrix.of m
  change Function.Injective A.mulVecLin ↔ Submodule.span (ZMod 2) (Set.range A.row) = ⊤
  rw [← LinearMap.ker_eq_bot]
  -- Rank–nullity, with the rank computed from the rows (row rank = column rank).
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrank : A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := rfl
  rw [← hrank, Matrix.rank_eq_finrank_span_row, Module.finrank_fin_fun] at hrn
  constructor
  · intro hker
    rw [hker, finrank_bot, add_zero] at hrn
    apply Submodule.eq_top_of_finrank_eq
    rw [hrn, Module.finrank_fin_fun]
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hrn
    have h0 : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
