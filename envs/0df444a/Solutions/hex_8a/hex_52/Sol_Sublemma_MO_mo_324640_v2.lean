-- Prove2me | solution 1 for Sublemma.MO.mo_324640_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T21:00:09.531663+00:00
-- url     : https://prove2.me/submissions/e3135611-a1d2-413e-b0e6-101425538520

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_8c.Def_Sublemma_Defs_mo_324640

set_option autoImplicit false

open Sublemma.Defs.mo_324640
open MvPolynomial

theorem solution : ∀ (K : Type) [Field K] [CharZero K] (a b c d e x y : K),
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y ∧
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      48 * gM (minorMatrix (cat a b c d e)) x y := by
  intro K _ _ a b c d e x y
  have hg : explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y := by
    simp [explicitH, gM, minorMatrix, cat, Fin.sum_univ_succ, Matrix.det_fin_two, Matrix.submatrix, Fin.succAbove]
    ring
  refine ⟨hg, ?_⟩
  rw [← hg]
  have h2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 2
  have h3 (i : Fin 2) : pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 3
  have h4 (i : Fin 2) : pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 4
  simp [hessDet, quartic, h2, h3, h4, explicitH]
  ring
