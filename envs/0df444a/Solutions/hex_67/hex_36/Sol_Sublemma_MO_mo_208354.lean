-- Prove2me | solution 1 for Sublemma.MO.mo_208354
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:14.684951+00:00
-- url     : https://prove2.me/submissions/f7e60bda-0fd9-468a-a4ad-186154294168

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Definitions.hex_95.hex_ae.Def_Sublemma_Defs_mo_208354

set_option autoImplicit false

open Sublemma.Defs.mo_208354
open Problem

open MvPolynomial

theorem solution : ¬ (invariants = (degreeOne : Set P)) := by
  intro h
  have hmem : (X 1 : P) ∈ (degreeOne : Set P) :=
    Algebra.subset_adjoin (Or.inr rfl)
  rw [← h] at hmem
  have hzero : coadjoint ![1, 0, 0] (X 1 : P) = 0 := hmem ![1, 0, 0]
  have heval := congrArg (eval (fun _ : Fin 3 => (1 : ℂ))) hzero
  simp [coadjoint, pderiv_X] at heval
