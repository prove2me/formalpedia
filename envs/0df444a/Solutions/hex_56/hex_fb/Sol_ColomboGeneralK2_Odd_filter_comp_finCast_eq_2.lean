-- Prove2me | solution 2 for ColomboGeneralK2.Odd.filter_comp_finCast_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:34.040131+00:00
-- url     : https://prove2.me/submissions/713b179b-1b93-4d92-aaae-a8fc59da783a

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n m : Nat} [NeZero n] [NeZero m] (K : Fin m → ℝ) (τ : ℝ)
    (h : n = m) :
    (Finset.univ.filter (fun i : Fin n => K ⟨(i : Nat), by omega⟩ = τ)) =
      (Finset.univ.filter (fun i : Fin m => K i = τ)).map (finCastShuffleEmb h.symm).toEmbedding := by
  ext j
  rw [Finset.mem_map]
  constructor
  · intro hi
    refine ⟨finCastShuffleEmb h j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvj : K ⟨(j : Nat), by omega⟩ = τ := (Finset.mem_filter.mp hi).2
      exact hvj
    · ext
      rfl
  · intro hi
    rcases hi with ⟨i, hj, hij⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hvi : K i = τ := (Finset.mem_filter.mp hj).2
    have hcast : finCastShuffleEmb h.symm i = j := hij
    have hval : (j : Nat) = (i : Nat) := congrArg (Fin.val : Fin n → Nat) hcast.symm
    have heq : (⟨(j : Nat), by omega⟩ : Fin m) = i := Fin.ext hval
    rw [heq]
    exact hvi
end ColomboGeneralK2.Odd
