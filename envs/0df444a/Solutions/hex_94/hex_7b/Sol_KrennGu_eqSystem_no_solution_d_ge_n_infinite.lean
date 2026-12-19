-- Prove2me | solution 1 for KrennGu.eqSystem_no_solution_d_ge_n_infinite
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:31:07.855351+00:00
-- url     : https://prove2.me/submissions/7b2e9f92-6f0c-4979-8248-1edf65524ce1

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Theorems.hex_16.hex_c0.Thm_KrennGu_universal_color_locking

open scoped BigOperators
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000

open KrennGu in
theorem solution {F : Type*} [Field F] [Infinite F] {N D : ℕ} (hN : 4 ≤ N) (hD : D ≥ N)
    (W : WeightsN N D F) : ¬ EqSystemN N D W := by
  intro hW
  let u0 : Fin N := ⟨0, by omega⟩
  obtain ⟨v_of, _⟩ := universal_color_locking hN (by omega) W hW u0
  have hcard := Fintype.card_le_of_injective v_of v_of.injective
  simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique] at hcard
  omega
