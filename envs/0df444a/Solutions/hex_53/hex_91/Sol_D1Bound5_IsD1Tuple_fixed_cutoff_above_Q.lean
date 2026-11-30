-- Prove2me | solution 1 for D1Bound5.IsD1Tuple.fixed_cutoff_above_Q
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:24:22.405995+00:00
-- url     : https://prove2.me/submissions/3feed8ea-1eae-4c95-907d-bc726eeeabae

import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_98.hex_91.Def_D1Bound5_SmallExtensionSymmetry_Definitions
import Theorems.hex_e0.hex_b8.Thm_D1Bound5_IsD1Tuple_finiteQ_upper_of_lower
import Theorems.hex_f4.hex_d5.Thm_D1Bound5_IsD1Tuple_fixed_cutoff_retained_gap
import Theorems.hex_d7.hex_b6.Thm_D1Bound5_OneSmallCutoffRow_start_overlap_real
import Theorems.hex_2c.hex_cf.Thm_D1Bound5_fixed_cutoff_start_above_Q
import Theorems.hex_9e.hex_2c.Thm_D1Bound5_norm_sq_full_ring_equiv
import Theorems.hex_b1.hex_ab.Thm_D1Bound5_oneSmallCutoffRows_valid
import Theorems.hex_d3.hex_c8.Thm_D1Bound5_one_le_norm_integer
import Theorems.hex_db.hex_dd.Thm_D1Bound5_smallExtensionSymmetry_norm

section
open Finset
open scoped NumberField
open Module

namespace D1Bound5
open QuadInt



/-- An actual normalized fixed-triple sextuple above its printed cutoff
already lies strictly above the upper Q endpoint. This joins the exact
rational cutoff table, retained growth and the actual Q polynomials. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (a : Fin 6 → 𝓞 K) (ha : IsD1Tuple a)
    (hmon : Monotone (fun i => ‖phi (a i : K)‖))
    (r : OneSmallCutoffRow) (hr : r ∈ oneSmallCutoffRows)
    (e : QuadInt r.triple.tau r.triple.nu ≃+* 𝓞 K)
    (sgn conj : Bool)
    (h0 : smallExtensionSymmetry sgn conj (e.symm (a 0)) = r.triple.anchorA)
    (h1 : smallExtensionSymmetry sgn conj (e.symm (a 1)) = r.triple.anchorB)
    (h2 : smallExtensionSymmetry sgn conj (e.symm (a 2)) = r.triple.anchorS)
    (hlarge : (r.triple.cutoff : ℝ) ≤ ‖phi (a 3 : K)‖^2) :
    ‖phi (a 4 : K)‖^7/(9*‖phi (a 3 : K)‖^2*(1+1/4000 : ℝ)) <
      ‖phi (a 5 : K)‖ := by
  let A := ‖phi (a 0 : K)‖
  let S := ‖phi (a 2 : K)‖
  let T := ‖phi (a 3 : K)‖
  let C := ‖phi (a 4 : K)‖
  let D := ‖phi (a 5 : K)‖
  have hA : 1 ≤ A := one_le_norm_integer hK phi (ha.2.1 0)
  have hS : 0 < S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_norm_integer hK phi (ha.2.1 2))
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_norm_integer hK phi (ha.2.1 3))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_norm_integer hK phi (ha.2.1 4))
  have hv := oneSmallCutoffRows_valid r hr
  have hSsq : S^2 = (r.s0 : ℝ) := by
    have hn : ‖phi (a 2 : K)‖^2 =
        ((smallExtensionSymmetry sgn conj (e.symm (a 2))).norm : ℝ) := by
      simpa only [smallExtensionSymmetry_norm,RingEquiv.apply_symm_apply] using
        norm_sq_full_ring_equiv e phi (e.symm (a 2))
    rw [h2] at hn
    simpa [S,OneSmallCutoffRow.s0] using hn
  have hover := r.start_overlap_real hv S T hS hSsq hlarge
  have hg := IsD1Tuple.fixed_cutoff_retained_gap hK phi a ha hmon r hr e sgn conj h0 h1 h2 hlarge
  have hstart : C^7/(S^2*T^4) < D := by
    have hA2 : 1 ≤ A^2 := by nlinarith only [hA]
    calc
      _ ≤ A^2*C^7/(S^2*T^4) := by
        gcongr
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hA2 (pow_nonneg hC.le 7)
      _ < D := hg.2.2.1
  have hcoefpos : 0 < (r.retainedCoefficient : ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hK,_⟩ := hv
    have hh : (1 : ℝ) < (r.retainedCoefficient : ℝ) := by exact_mod_cast hK
    linarith only [hh]
  have hleft := fixed_cutoff_start_above_Q (r.retainedCoefficient : ℝ) S T C D
    hcoefpos hS hT hC hg.1 hstart hover
  exact IsD1Tuple.finiteQ_upper_of_lower hK phi a ha hmon
    hg.2.2.2.1.le hg.2.2.2.2.2.1.le hleft.le

end D1Bound5
end
