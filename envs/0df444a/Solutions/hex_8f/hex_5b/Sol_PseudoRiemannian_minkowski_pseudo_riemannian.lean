-- Prove2me | solution 1 for PseudoRiemannian.minkowski_pseudo_riemannian
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:10:50.260048+00:00
-- url     : https://prove2.me/submissions/87b345e4-80d5-4fb9-b42e-2b0eaa65176b

import Mathlib
import Definitions.hex_2b.hex_8f.Def_PseudoRiemannian

open PseudoRiemannian Matrix
open scoped ContDiff

set_option autoImplicit false

theorem solution :
    IsPseudoRiemannian (fun _ : Spc 4 => etaM) minkDiag := by
  refine ⟨?_, ?_, ?_⟩
  · intro x i j
    change etaM i j = etaM j i
    by_cases h : i = j
    · subst j
      rfl
    · simp [etaM, Matrix.diagonal, h, Ne.symm h]
  · intro i j
    exact contDiff_const
  · intro x
    refine ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ), ?_, ?_⟩
    · simp
    · simp [etaM]
