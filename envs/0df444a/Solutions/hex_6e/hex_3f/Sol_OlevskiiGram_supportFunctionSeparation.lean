-- Prove2me | solution 1 for OlevskiiGram.supportFunctionSeparation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:27:39.171766+00:00
-- url     : https://prove2.me/submissions/8424e0a7-4cf6-4592-91c7-6a73b15b3b77

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K L : Set V)
    (hKcpt : IsCompact K) (hLcpt : IsCompact L)
    (_hKconv : Convex ℝ K) (hLconv : Convex ℝ L)
    (_hKnonempty : K.Nonempty) (hLnonempty : L.Nonempty)
    (hsupport :
      ∀ a : V,
        sSup ((fun x : V => inner ℝ a x) '' K) ≤
          sSup ((fun y : V => inner ℝ a y) '' L)) :
    K ⊆ L := by
  intro x hxK
  by_contra hxL
  rcases exists_norm_eq_iInf_of_complete_convex hLnonempty hLcpt.isComplete hLconv x with
    ⟨y₀, hy₀L, hy₀min⟩
  let a : V := x - y₀
  have hvariational : ∀ y ∈ L, inner ℝ a (y - y₀) ≤ 0 := by
    simpa [a] using (norm_eq_iInf_iff_real_inner_le_zero hLconv hy₀L).mp hy₀min
  have hLupper :
      ∀ b ∈ ((fun y : V => inner ℝ a y) '' L), b ≤ inner ℝ a y₀ := by
    rintro b ⟨y, hyL, rfl⟩
    have hy := hvariational y hyL
    have hy' : inner ℝ a y - inner ℝ a y₀ ≤ 0 := by
      simpa [inner_sub_right] using hy
    linarith
  have hLsup_le :
      sSup ((fun y : V => inner ℝ a y) '' L) ≤ inner ℝ a y₀ := by
    exact csSup_le ⟨inner ℝ a y₀, ⟨y₀, hy₀L, rfl⟩⟩ hLupper
  have hKbdd : BddAbove ((fun x : V => inner ℝ a x) '' K) := by
    exact hKcpt.bddAbove_image (by fun_prop)
  have hx_le_Ksup : inner ℝ a x ≤ sSup ((fun x : V => inner ℝ a x) '' K) := by
    exact le_csSup hKbdd ⟨x, hxK, rfl⟩
  have hx_le_y₀ : inner ℝ a x ≤ inner ℝ a y₀ :=
    hx_le_Ksup.trans ((hsupport a).trans hLsup_le)
  have hx_ne_y₀ : x ≠ y₀ := by
    intro hxy
    apply hxL
    simpa [hxy] using hy₀L
  have hstrict : inner ℝ a y₀ < inner ℝ a x := by
    have hpos : 0 < inner ℝ a x - inner ℝ a y₀ := by
      have hdiff : inner ℝ a x - inner ℝ a y₀ = inner ℝ a a := by
        rw [← inner_sub_right]
      rw [hdiff, real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx_ne_y₀))
    linarith
  linarith
end OlevskiiGram
