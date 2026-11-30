-- Prove2me | solution 1 for OAI.NCHitting.Formula.size_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T09:25:21.367744+00:00
-- url     : https://prove2.me/submissions/436e43ad-6643-4809-a030-df1d41f0a7a5

-- Generated from openai/math@1581d4c lean/OAI/Algebra/FormulaHitting/Formula.lean:L29-L49
-- (upload_full_project.md Phase 4): solution for node OAI.NCHitting.Formula.size_le_one_iff. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_06.hex_ab.Def_FormulaHitting
import Definitions.hex_0e.hex_5f.Def_OAI_Algebra_FormulaHitting_Wronskian
import Definitions.hex_ad.hex_68.Def_OAI_Algebra_FormulaHitting_NumeratorRows
import Definitions.hex_31.hex_9f.Def_OAI_Algebra_FormulaHitting_OrderBasis
import Definitions.hex_38.hex_8e.Def_OAI_Algebra_FormulaHitting_Multiplicity
import Definitions.hex_a9.hex_de.Def_OAI_Algebra_FormulaHitting_Formula

-- ---- from OAI.Algebra.FormulaHitting.Formula ----
namespace OAI

namespace NCHitting

namespace Formula

theorem size_pos {F : Type*} {n : ℕ} (f : Formula F n) : 0 < f.size := by
  cases f <;> simp [size]

theorem size_le_one_iff {F : Type*} {n : ℕ} (f : Formula F n) :
    f.size ≤ 1 ↔ (∃ a, f = scalar a) ∨ (∃ i, f = var i) := by
  cases f with
  | scalar a => simp [size]
  | var i => simp [size]
  | add f g =>
    have hf := size_pos f
    have hg := size_pos g
    constructor
    · intro h
      simp only [size] at h
      omega
    · rintro (⟨a, h⟩ | ⟨i, h⟩) <;> cases h
  | mul f g =>
    have hf := size_pos f
    have hg := size_pos g
    constructor
    · intro h
      simp only [size] at h
      omega
    · rintro (⟨a, h⟩ | ⟨i, h⟩) <;> cases h

end Formula

end NCHitting

end OAI

-- ---- platform node ----
open OAI OAI.NCHitting OAI.NCHitting.Formula


theorem solution : type_of% @_root_.OAI.NCHitting.Formula.size_le_one_iff := @_root_.OAI.NCHitting.Formula.size_le_one_iff
